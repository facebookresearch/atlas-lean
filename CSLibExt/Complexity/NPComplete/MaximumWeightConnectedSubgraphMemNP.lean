/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.MapFirst
import MathlibExt.Computability.TuringMachine.Iteration
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.Sort

/-!
# MAXIMUM WEIGHT CONNECTED SUBGRAPH belongs to NP

This module proves `maximumWeightConnectedSubgraph_mem_NP`. An instance `(n, E, W, (B₁, B₂))` has
the weights `w(v) = a_v - b_v` for `W = ((a₀, b₀), …)` and the bound `B₁ - B₂`. A certificate has
two parts.

* A certificate of GRAPH COLORING for the instance `(n, E, n)`, checked by the verifier
  `GraphColoring.Verification.gcCheck`. Both problems define well-formed edge lists alike, and
  every graph on `n` vertices is `n`-colorable, so `(n, E, n)` is a yes-instance of GRAPH COLORING
  exactly when the edge list is well formed (`gc_complete`, `gc_sound`). The weight list must
  also have `n` entries, which `frameCountEq` checks.
* A list of entries `(v, p, d, A, B)`, one for each vertex `v` of a vertex set `S`, by increasing
  `v`. The first entry is the root. Every other entry has a parent `p`: the vertex of an entry of
  smaller depth `d`, joined to `v` by an edge. Following parents reaches the root inside `S`, so
  the subgraph induced on `S` is connected. The running sums `A` and `B` are `B₂ + a_v` and
  `B₁ + b_v` at the first entry and add `a_v` and `b_v` at each later entry, and the last entry
  has `B ≤ A`, that is, `B₁ + ∑_{v ∈ S} b_v ≤ B₂ + ∑_{v ∈ S} a_v`.

`check_sound` and `check_complete` relate the check to the problem on decoded instances. A
feasible instance passes with its vertex set sorted, the root at its smallest vertex, the distance
to the root in the induced subgraph as depth, and, for every other vertex, a neighbour one step
closer to the root as parent. `checkRaw` reads the check on raw bit strings with the loops over
frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`; it reads consecutive entries in lockstep
by pairing the list with itself shifted by one entry. The running sums need a check of `a + b = c`
on binary numbers, built here as a bounded iteration of a step that reads one bit of each number
(`polyNatAdd`). A yes-instance `x` has a certificate of at most `300 (|x| + 1)²` bits.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

-- An entry `(v, p, d, A, B)` of a certificate: a vertex `v` of the vertex set, its parent `p`
-- (ignored for the root), its depth `d`, and the running sums `A` and `B`.
private abbrev Entry := ℕ × ℕ × ℕ × ℕ × ℕ

private abbrev Certificate := List Entry

-- The positive and the negative part of the weight of the vertex `v`.
private def pos (W : List (ℕ × ℕ)) (v : ℕ) : ℕ := (W.getD v (0, 0)).1

private def neg (W : List (ℕ × ℕ)) (v : ℕ) : ℕ := (W.getD v (0, 0)).2

-- An edge of `E` joins the vertex of the entry `e` and its parent.
private def joined (E : List (ℕ × ℕ)) (e : Entry) : Bool :=
  E.any fun f => (decide (f.1 = e.1) && decide (f.2 = e.2.1)) ||
    (decide (f.1 = e.2.1) && decide (f.2 = e.1))

-- Some entry of `C` has the parent of `e` as its vertex and a smaller depth than `e`.
private def hasParent (C : Certificate) (e : Entry) : Bool :=
  C.any fun f => decide (f.1 = e.2.1) && decide (f.2.2.1 < e.2.2.1)

-- The entry `e` has its vertex below `n`, and that vertex is the root `r` or `e` has a parent
-- joined to it by an edge.
private def entryOk (n : ℕ) (E : List (ℕ × ℕ)) (C : Certificate) (r : ℕ) (e : Entry) : Bool :=
  decide (e.1 < n) && (decide (e.1 = r) || (hasParent C e && joined E e))

-- Consecutive entries `e` and `f`: the vertex of `f` is larger, and the running sums of `f` add
-- the weight parts of its vertex to those of `e`.
private def stepOk (W : List (ℕ × ℕ)) (e f : Entry) : Bool :=
  decide (e.1 < f.1) && decide (e.2.2.2.1 + pos W f.1 = f.2.2.2.1) &&
    decide (e.2.2.2.2 + neg W f.1 = f.2.2.2.2)

-- The running sums along a nonempty list of entries, ending with `B ≤ A` at the last entry.
private def chainOk (W : List (ℕ × ℕ)) : Certificate → Bool
  | [] => false
  | [e] => decide (e.2.2.2.2 ≤ e.2.2.2.1)
  | e :: f :: C => stepOk W e f && chainOk W (f :: C)

-- The first entry starts the running sums at `B₂` and `B₁`.
private def firstOk (W : List (ℕ × ℕ)) (b₁ b₂ : ℕ) (e : Entry) : Bool :=
  decide (b₂ + pos W e.1 = e.2.2.2.1) && decide (b₁ + neg W e.1 = e.2.2.2.2)

-- The check of a list of entries against a decoded instance `(n, E, W, (B₁, B₂))`.
private def check (i : MaximumWeightConnectedSubgraphInstance) : Certificate → Bool
  | [] => false
  | e :: C => firstOk i.2.2.1 i.2.2.2.1 i.2.2.2.2 e && chainOk i.2.2.1 (e :: C) &&
      (e :: C).all (entryOk i.1 i.2.1 (e :: C) e.1)

-- Along a passing chain, the running sums of its first entry plus the weight parts of the other
-- entries end with `B ≤ A`.
private theorem chainOk_sum {W : List (ℕ × ℕ)} : ∀ {C : Certificate} {e : Entry},
    chainOk W (e :: C) = true →
      e.2.2.2.2 + (C.map fun f => neg W f.1).sum ≤ e.2.2.2.1 + (C.map fun f => pos W f.1).sum
  | [], e, h => by simpa [chainOk] using h
  | f :: C, e, h => by
    simp only [chainOk, stepOk, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨⟨-, hA⟩, hB⟩, hC⟩ := h
    have := chainOk_sum hC
    simp only [List.map_cons, List.sum_cons]
    omega

-- Along a passing chain, the vertices increase.
private theorem chainOk_chain {W : List (ℕ × ℕ)} : ∀ {C : Certificate},
    chainOk W C = true → (C.map Prod.fst).IsChain (· < ·)
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | e :: f :: C, h => by
    simp only [chainOk, stepOk, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa [List.isChain_cons_cons] using ⟨h.1.1.1, chainOk_chain h.2⟩

-- The weights of the vertices of a list of entries, split into positive and negative parts.
private theorem sum_sub (W : List (ℕ × ℕ)) : ∀ C : Certificate,
    (C.map ((fun a => (pos W a : ℤ) - neg W a) ∘ Prod.fst)).sum =
      ((C.map fun f => pos W f.1).sum : ℤ) - ((C.map fun f => neg W f.1).sum : ℤ)
  | [] => by simp
  | f :: C => by
    simp only [List.map_cons, List.sum_cons, Function.comp_apply, Nat.cast_add, sum_sub W C]
    ring

private theorem adj_iff {i : MaximumWeightConnectedSubgraphInstance} {u v : Fin i.1} :
    (Graph i).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ i.2.1 ∨ (v.val, u.val) ∈ i.2.1) :=
  Iff.rfl

/-- **Soundness.** On a well-formed instance, a passing list of entries gives a vertex set that
induces a connected subgraph of weight at least the bound: the vertices of the entries. -/
private theorem check_sound {i : MaximumWeightConnectedSubgraphInstance} (hw : WellFormed i)
    {C : Certificate} (h : check i C = true) : MaximumWeightConnectedSubgraphFeasible i := by
  classical
  obtain ⟨n, E, W, b₁, b₂⟩ := i
  cases C with
  | nil => simp [check] at h
  | cons e₀ C' =>
  simp only [check, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨⟨hfirst, hchain⟩, hent⟩ := h
  generalize hC : e₀ :: C' = C at hchain hent
  have he₀ : e₀ ∈ C := hC ▸ List.mem_cons_self
  have hlt : ∀ e ∈ C, e.1 < n := fun e he => by
    have := hent e he
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at this
    exact this.1
  have hnd : (C.map Prod.fst).Nodup :=
    (chainOk_chain hchain).pairwise.imp fun h => ne_of_lt h
  let S : Finset (Fin n) := Finset.univ.filter fun v => v.val ∈ C.map Prod.fst
  have hmemS : ∀ e ∈ C, ∀ he : e.1 < n, (⟨e.1, he⟩ : Fin n) ∈ S := fun e he _ => by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map]
    exact ⟨e, he, rfl⟩
  refine ⟨S, ?_, ?_⟩
  · let G := (Graph (n, E, W, b₁, b₂)).induce (S : Set (Fin n))
    let r : S := ⟨⟨e₀.1, hlt e₀ he₀⟩, hmemS e₀ he₀ _⟩
    have hreach : ∀ e (he : e ∈ C) (hen : e.1 < n),
        G.Reachable r ⟨⟨e.1, hen⟩, hmemS e he hen⟩ := by
      intro e he
      induction hd : e.2.2.1 using Nat.strong_induction_on generalizing e with
      | _ d ih =>
        intro hen
        have hok := hent e he
        simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hok
        rcases hok.2 with hroot | ⟨hpar, hjoin⟩
        · have : (⟨⟨e.1, hen⟩, hmemS e he hen⟩ : S) = r := by
            apply Subtype.ext; apply Fin.ext; simp [r, hroot]
          rw [this]
        · simp only [hasParent, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpar
          obtain ⟨f, hf, hfv, hfd⟩ := hpar
          simp only [joined, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
            decide_eq_true_eq] at hjoin
          obtain ⟨g, hg, hg'⟩ := hjoin
          have hfn : f.1 < n := hlt f hf
          have hrf := ih f.2.2.1 (hd ▸ hfd) f hf rfl hfn
          have hne : g.1 ≠ g.2 := (hw.1.2 g hg).2.2.1
          have hadj : G.Adj ⟨⟨e.1, hen⟩, hmemS e he hen⟩ ⟨⟨f.1, hfn⟩, hmemS f hf hfn⟩ := by
            change (Graph (n, E, W, b₁, b₂)).Adj ⟨e.1, hen⟩ ⟨f.1, hfn⟩
            rw [adj_iff]
            refine ⟨fun h => hne ?_, ?_⟩
            · have := congrArg Fin.val h
              dsimp only at this
              omega
            · dsimp only
              rcases hg' with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
              · exact Or.inl ((show (e.1, f.1) = g from Prod.ext h₁.symm (hfv.trans h₂.symm)) ▸ hg)
              · exact Or.inr ((show (f.1, e.1) = g from Prod.ext (hfv.trans h₁.symm) h₂.symm) ▸ hg)
          exact hrf.trans hadj.symm.reachable
    rw [SimpleGraph.connected_iff]
    refine ⟨fun u v => ?_, ⟨r⟩⟩
    have hu : ∀ w : S, G.Reachable r w := by
      rintro ⟨⟨a, ha⟩, haS⟩
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_map] at haS
      obtain ⟨e, he, rfl⟩ := haS
      exact hreach e he ha
    exact (hu u).symm.trans (hu v)
  · -- The weight of `S`.
    have hS : S.map Fin.valEmbedding = (C.map Prod.fst).toFinset := by
      ext a
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, S,
        Fin.valEmbedding_apply, List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨v, ⟨e, he, hev⟩, rfl⟩
        exact ⟨e, he, hev⟩
      · rintro ⟨e, he, rfl⟩
        exact ⟨⟨e.1, hlt e he⟩, ⟨e, he, rfl⟩, rfl⟩
    have hsum : ∑ v ∈ S, weight (n, E, W, b₁, b₂) v =
        ((C.map Prod.fst).map fun a => (pos W a : ℤ) - neg W a).sum := by
      rw [← List.sum_toFinset _ hnd, ← hS, Finset.sum_map]
      rfl
    have hkey := chainOk_sum (hC ▸ hchain : chainOk W (e₀ :: C') = true)
    simp only [firstOk, Bool.and_eq_true, decide_eq_true_eq] at hfirst
    rw [hsum, ← hC]
    simp only [bound, List.map_cons, List.sum_cons, List.map_map]
    rw [sum_sub]
    omega


/-! ### Completeness -/

-- A vertex other than the target `r` has a neighbour closer to `r`.
private theorem exists_closer {V : Type*} {G : SimpleGraph V} {w r : V} (hwr : G.Reachable w r)
    (hw : w ≠ r) : ∃ u, G.Adj w u ∧ G.dist u r < G.dist w r := by
  obtain ⟨p, hp⟩ := hwr.exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hw
  | cons h p' =>
    refine ⟨_, h, ?_⟩
    have := SimpleGraph.dist_le p'
    rw [SimpleGraph.Walk.length_cons] at hp
    omega

-- The certificate built from vertices `ws` of `S`: each vertex `w` with its parent `par w`, its
-- depth `dep w` and the running sums, started at `a` and `b`.
private def certOf {n : ℕ} {S : Finset (Fin n)} (W : List (ℕ × ℕ)) (par : S → S) (dep : S → ℕ) :
    ℕ → ℕ → List S → Certificate
  | _, _, [] => []
  | a, b, w :: ws =>
    (w.val.val, (par w).val.val, dep w, a + pos W w.val.val, b + neg W w.val.val) ::
      certOf W par dep (a + pos W w.val.val) (b + neg W w.val.val) ws

section certOf

variable {n : ℕ} {S : Finset (Fin n)} {W : List (ℕ × ℕ)} {par : S → S} {dep : S → ℕ}

private theorem mem_certOf : ∀ {a b : ℕ} {ws : List S} {e : Entry},
    e ∈ certOf W par dep a b ws →
      ∃ w ∈ ws, e.1 = w.val.val ∧ e.2.1 = (par w).val.val ∧ e.2.2.1 = dep w
  | _, _, [], _, h => by simp [certOf] at h
  | a, b, w :: ws, e, h => by
    simp only [certOf, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨w, List.mem_cons_self, rfl, rfl, rfl⟩
    · obtain ⟨w', hw', h⟩ := mem_certOf h
      exact ⟨w', List.mem_cons_of_mem _ hw', h⟩

private theorem exists_certOf : ∀ {a b : ℕ} {ws : List S} {w : S}, w ∈ ws →
    ∃ e ∈ certOf W par dep a b ws, e.1 = w.val.val ∧ e.2.2.1 = dep w
  | _, _, [], _, h => by simp at h
  | a, b, w' :: ws, w, h => by
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨_, List.mem_cons_self, rfl, rfl⟩
    · obtain ⟨e, he, h⟩ := exists_certOf (a := a + pos W w'.val.val)
        (b := b + neg W w'.val.val) h
      exact ⟨e, List.mem_cons_of_mem _ he, h⟩

private theorem map_fst_certOf : ∀ {a b : ℕ} {ws : List S},
    (certOf W par dep a b ws).map Prod.fst = ws.map fun w => w.val.val
  | _, _, [] => rfl
  | a, b, w :: ws => by
    simp only [certOf, List.map_cons, map_fst_certOf]

private theorem le_certOf : ∀ {a b : ℕ} {ws : List S} {e : Entry},
    e ∈ certOf W par dep a b ws →
      e.2.2.2.1 ≤ a + (ws.map fun w => pos W w.val.val).sum ∧
        e.2.2.2.2 ≤ b + (ws.map fun w => neg W w.val.val).sum
  | _, _, [], _, h => by simp [certOf] at h
  | a, b, w :: ws, e, h => by
    simp only [certOf, List.mem_cons] at h
    simp only [List.map_cons, List.sum_cons]
    rcases h with rfl | h
    · dsimp only
      omega
    · have := le_certOf h
      omega

private theorem chainOk_certOf : ∀ {a b : ℕ} {ws : List S}, ws ≠ [] →
    (ws.map fun w => w.val.val).IsChain (· < ·) →
    b + (ws.map fun w => neg W w.val.val).sum ≤ a + (ws.map fun w => pos W w.val.val).sum →
      chainOk W (certOf W par dep a b ws) = true
  | _, _, [], h, _, _ => absurd rfl h
  | a, b, [w], _, _, hs => by
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at hs
    simp only [certOf, chainOk, decide_eq_true_eq]
    omega
  | a, b, w :: w' :: ws, _, hc, hs => by
    rw [List.map_cons, List.map_cons, List.isChain_cons_cons] at hc
    have ih := chainOk_certOf (a := a + pos W w.val.val)
      (b := b + neg W w.val.val) (ws := w' :: ws) (List.cons_ne_nil _ _)
      (by rw [List.map_cons]; exact hc.2)
      (by simp only [List.map_cons, List.sum_cons] at hs ⊢; omega)
    simp only [certOf] at ih ⊢
    simp only [chainOk, stepOk, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hc.1, trivial⟩, trivial⟩, ih⟩

end certOf

-- The weights of a list of vertices, split into positive and negative parts.
private theorem sum_sub' {n : ℕ} {S : Finset (Fin n)} (W : List (ℕ × ℕ)) : ∀ ws : List S,
    (ws.map fun w => (pos W w.val.val : ℤ) - neg W w.val.val).sum =
      ((ws.map fun w => pos W w.val.val).sum : ℤ) - ((ws.map fun w => neg W w.val.val).sum : ℤ)
  | [] => by simp
  | w :: ws => by
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, sum_sub' W ws]
    ring

/-- **Completeness.** A vertex set that induces a connected subgraph of weight at least the bound
gives a passing list of entries, one for each vertex of the set, with fields small enough for a
short certificate. -/
private theorem check_complete {i : MaximumWeightConnectedSubgraphInstance}
    (hf : MaximumWeightConnectedSubgraphFeasible i) :
    ∃ C : Certificate, check i C = true ∧ C.length ≤ i.1 ∧
      (∀ e ∈ C, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.2.2.1 < i.1) ∧
      ∀ e ∈ C, e.2.2.2.1 ≤ i.2.2.2.2 + ((C.map Prod.fst).map (pos i.2.2.1)).sum ∧
        e.2.2.2.2 ≤ i.2.2.2.1 + ((C.map Prod.fst).map (neg i.2.2.1)).sum := by
  classical
  obtain ⟨n, E, W, b₁, b₂⟩ := i
  obtain ⟨S, hconn, hsum⟩ := hf
  change Finset (Fin n) at S
  let G := (Graph (n, E, W, b₁, b₂)).induce (S : Set (Fin n))
  let ws : List S := (Finset.univ : Finset S).sort (· ≤ ·)
  have hnd : ws.Nodup := Finset.sort_nodup _ _
  have hmem : ∀ w, w ∈ ws := fun w => (Finset.mem_sort _).mpr (Finset.mem_univ w)
  have hlt : ws.Pairwise (· < ·) :=
    ((Finset.pairwise_sort _ _).and hnd).imp fun h => lt_of_le_of_ne h.1 h.2
  obtain ⟨w₀⟩ := hconn.nonempty
  have hne : ws ≠ [] := List.ne_nil_of_mem (hmem w₀)
  let r : S := ws.head hne
  let par : S → S := fun w =>
    if hw : w ≠ r then Classical.choose (exists_closer (hconn.preconnected w r) hw) else w
  let dep : S → ℕ := fun w => G.dist w r
  have hpar : ∀ w, w ≠ r → G.Adj w (par w) ∧ dep (par w) < dep w := by
    intro w hw
    simp only [par, dep, dite_eq_left hw]
    exact Classical.choose_spec (exists_closer (hconn.preconnected w r) hw)
  have hdep : ∀ w, dep w < n := by
    intro w
    obtain ⟨p, hp, hl⟩ := (hconn.preconnected w r).exists_path_of_dist
    have h₁ : p.length < Fintype.card (S : Set (Fin n)) := hp.length_lt
    have h₂ : Fintype.card (S : Set (Fin n)) ≤ n :=
      (Fintype.card_le_of_injective (fun v : (S : Set (Fin n)) => v.val)
        Subtype.val_injective).trans (by simp)
    change G.dist w r < n
    exact lt_of_eq_of_lt hl.symm (lt_of_lt_of_le h₁ h₂)
  -- The vertex values of `ws` increase.
  have hchain : (ws.map fun w => w.val.val).IsChain (· < ·) :=
    List.isChain_iff_pairwise.mpr (List.pairwise_map.mpr (hlt.imp fun h => h))
  -- The weight condition along `ws`.
  have hws : b₁ + (ws.map fun w => neg W w.val.val).sum ≤
      b₂ + (ws.map fun w => pos W w.val.val).sum := by
    have hS : ∑ v ∈ S, weight (n, E, W, b₁, b₂) v =
        (ws.map fun w => (pos W w.val.val : ℤ) - neg W w.val.val).sum := by
      rw [← Finset.sum_coe_sort S, ← Finset.sort_toFinset (Finset.univ : Finset S) (· ≤ ·),
        List.sum_toFinset _ hnd]
      rfl
    rw [hS, sum_sub'] at hsum
    simp only [bound] at hsum
    omega
  refine ⟨certOf W par dep b₂ b₁ ws, ?_, ?_, ?_, ?_⟩
  · -- the check passes
    obtain ⟨w, ws', hws'⟩ : ∃ w ws', ws = w :: ws' := List.exists_cons_of_ne_nil hne
    have hrw : r = w := by simp only [r, hws', List.head_cons]
    have hcert : certOf W par dep b₂ b₁ ws = (w.val.val, (par w).val.val, dep w,
        b₂ + pos W w.val.val, b₁ + neg W w.val.val) ::
          certOf W par dep (b₂ + pos W w.val.val) (b₁ + neg W w.val.val) ws' := by
      rw [hws']; rfl
    have hck := chainOk_certOf (par := par) (dep := dep) hne hchain hws
    rw [hcert] at hck ⊢
    simp only [check, Bool.and_eq_true, List.all_eq_true]
    refine ⟨⟨by simp [firstOk], hck⟩, fun e he => ?_⟩
    rw [← hcert] at he ⊢
    obtain ⟨u, -, h₁, h₂, h₃⟩ := mem_certOf he
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
    refine ⟨h₁ ▸ u.val.isLt, ?_⟩
    by_cases hu : u = r
    · left
      rw [h₁, hu, hrw]
    · right
      obtain ⟨hadj, hd⟩ := hpar u hu
      obtain ⟨f, hf, hf₁, hf₂⟩ := exists_certOf (W := W) (par := par) (dep := dep) (a := b₂)
        (b := b₁) (hmem (par u))
      refine ⟨?_, ?_⟩
      · simp only [hasParent, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨f, hf, by rw [hf₁, h₂], by rw [hf₂, h₃]; exact hd⟩
      · simp only [joined, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true,
          decide_eq_true_eq]
        have hadj' := (adj_iff (i := (n, E, W, b₁, b₂))).mp (SimpleGraph.induce_adj.mp hadj)
        rcases hadj'.2 with h | h
        · exact ⟨_, h, Or.inl ⟨h₁.symm, h₂.symm⟩⟩
        · exact ⟨_, h, Or.inr ⟨h₂.symm, h₁.symm⟩⟩
  · -- the length
    have : (certOf W par dep b₂ b₁ ws).length = ws.length := by
      rw [← List.length_map Prod.fst, map_fst_certOf, List.length_map]
    rw [this, Finset.length_sort]
    simpa using Finset.card_le_univ S
  · intro e he
    obtain ⟨u, -, h₁, h₂, h₃⟩ := mem_certOf he
    exact ⟨h₁ ▸ u.val.isLt, h₂ ▸ (par u).val.isLt, h₃ ▸ hdep u⟩
  · intro e he
    rw [map_fst_certOf, List.map_map, List.map_map]
    exact le_certOf he


/-! ### The check on raw bit strings -/

-- The fields of a raw tuple `delimit t₀ ++ delimit t₁ ++ delimit t₂ ++ delimit t₃ ++ t₄`: an
-- instance `(n, E, W, B₁, B₂)` or an entry `(v, p, d, A, B)`.
private def fld₀ (q : List Bool) : List Bool := firstFrame q

private def fld₁ (q : List Bool) : List Bool := firstFrame (afterFrame q)

private def fld₂ (q : List Bool) : List Bool := firstFrame (afterFrame (afterFrame q))

private def fld₃ (q : List Bool) : List Bool := firstFrame (afterFrame (afterFrame (afterFrame q)))

private def fld₄ (q : List Bool) : List Bool := afterFrame (afterFrame (afterFrame (afterFrame q)))

-- `joined` for the entry `e`, on the edge `g`: read on `delimit e ++ g`.
private def joinedRaw (e g : List Bool) : Bool :=
  (decide (decodeNat (firstFrame g) = decodeNat (fld₀ e)) &&
      decide (decodeNat (afterFrame g) = decodeNat (fld₁ e))) ||
    (decide (decodeNat (firstFrame g) = decodeNat (fld₁ e)) &&
      decide (decodeNat (afterFrame g) = decodeNat (fld₀ e)))

-- `hasParent` for the entry `e`, on the entry `f`: read on `delimit e ++ f`.
private def parentRaw (e f : List Bool) : Bool :=
  decide (decodeNat (fld₀ f) = decodeNat (fld₁ e)) &&
    decide (decodeNat (fld₂ f) < decodeNat (fld₂ e))

-- `entryOk` on the entry `e`, read on `delimit (delimit x ++ w) ++ e` for the raw instance `x`
-- and the raw certificate `w`, whose first entry gives the root.
private def entryRaw (c e : List Bool) : Bool :=
  decide (decodeNat (fld₀ e) < decodeNat (fld₀ (firstFrame c))) &&
    (decide (decodeNat (fld₀ e) = decodeNat (fld₀ (firstFrame (afterFrame c)))) ||
      (anyF parentRaw e (afterFrame c) && anyF joinedRaw e (fld₁ (firstFrame c))))

-- The weight of the vertex `v` in the raw instance `x`: the frame of index `v` of the weights.
private def weightRaw (x v : List Bool) : List Bool := frameAt v (fld₂ x)

-- `stepOk` on consecutive entries `e` and `f`, read on `delimit x ++ delimit e ++ f`; after the
-- last entry `f` is empty, and the end of `chainOk` is checked.
private def linkRaw (x e f : List Bool) : Bool :=
  if f.isEmpty then !decide (decodeNat (fld₃ e) < decodeNat (fld₄ e))
  else decide (decodeNat (fld₀ e) < decodeNat (fld₀ f)) &&
    decide (decodeNat (fld₃ e) + decodeNat (firstFrame (weightRaw x (fld₀ f))) =
      decodeNat (fld₃ f)) &&
    decide (decodeNat (fld₄ e) + decodeNat (afterFrame (weightRaw x (fld₀ f))) =
      decodeNat (fld₄ f))

-- `firstOk` on the first entry `e`.
private def firstRaw (x e : List Bool) : Bool :=
  decide (decodeNat (fld₄ x) + decodeNat (firstFrame (weightRaw x (fld₀ e))) =
      decodeNat (fld₃ e)) &&
    decide (decodeNat (fld₃ x) + decodeNat (afterFrame (weightRaw x (fld₀ e))) =
      decodeNat (fld₄ e))

-- The check on the raw instance `x` and the raw certificate `w`: the chain of entries is read in
-- lockstep with itself shifted by one entry, with an empty frame after the last entry.
private def checkRaw (x w : List Bool) : Bool :=
  firstRaw x (firstFrame w) && all2 linkRaw x w (afterFrame w ++ delimit []) &&
    allF entryRaw (delimit x ++ w) w

/-! ### The raw check reads the decoded check -/

private theorem frames_of_decode {α : Type} [BitstringEncoding α] {w : List Bool} {C : List α}
    (h : bitDecode (α := List α) w = some C) :
    ∃ bs : List (List Bool), w = (bs.map delimit).flatten ∧
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) bs C := by
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some C at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb,
    List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem fields_of_decode {α β γ δ ε : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] [BitstringEncoding δ] [BitstringEncoding ε] {q : List Bool} {a : α}
    {b : β} {c : γ} {d : δ} {e : ε} (h : bitDecode q = some (a, b, c, d, e)) :
    bitDecode (fld₀ q) = some a ∧ bitDecode (fld₁ q) = some b ∧ bitDecode (fld₂ q) = some c ∧
      bitDecode (fld₃ q) = some d ∧ bitDecode (fld₄ q) = some e := by
  obtain ⟨h₀, k₁⟩ := decode_pair_fields h
  obtain ⟨h₁, k₂⟩ := decode_pair_fields k₁
  obtain ⟨h₂, k₃⟩ := decode_pair_fields k₂
  obtain ⟨h₃, h₄⟩ := decode_pair_fields k₃
  exact ⟨h₀, h₁, h₂, h₃, h₄⟩

private theorem entry_fields {q : List Bool} {e : Entry} (h : bitDecode q = some e) :
    decodeNat (fld₀ q) = e.1 ∧ decodeNat (fld₁ q) = e.2.1 ∧ decodeNat (fld₂ q) = e.2.2.1 ∧
      decodeNat (fld₃ q) = e.2.2.2.1 ∧ decodeNat (fld₄ q) = e.2.2.2.2 := by
  obtain ⟨v, p, d, A, B⟩ := e
  obtain ⟨h₀, h₁, h₂, h₃, h₄⟩ := fields_of_decode h
  exact ⟨Option.some.inj h₀, Option.some.inj h₁, Option.some.inj h₂, Option.some.inj h₃,
    Option.some.inj h₄⟩

private theorem entry_ne_nil {q : List Bool} {e : Entry} (h : bitDecode q = some e) : q ≠ [] := by
  rintro rfl
  have h0 : bitDecode (α := Entry) [] = none := rfl
  rw [h0] at h
  cases h

private theorem pair_fields {q : List Bool} {a b : ℕ} (h : bitDecode q = some (a, b)) :
    decodeNat (firstFrame q) = a ∧ decodeNat (afterFrame q) = b :=
  ⟨Option.some.inj (decode_pair_fields h).1, Option.some.inj (decode_pair_fields h).2⟩

private theorem weightRaw_eq {x : List Bool} {W : List (ℕ × ℕ)} (hW : bitDecode (fld₂ x) = some W)
    (v : List Bool) :
    decodeNat (firstFrame (weightRaw x v)) = pos W (decodeNat v) ∧
      decodeNat (afterFrame (weightRaw x v)) = neg W (decodeNat v) := by
  by_cases hv : decodeNat v < W.length
  · have h := frameAt_decode hW hv
    have hp := pair_fields (q := weightRaw x v) h
    simp only [pos, neg, List.getD_eq_getElem _ _ hv]
    exact hp
  · have hlt := frameLt_decode hW v
    rw [decide_eq_false hv] at hlt
    have h0 : weightRaw x v = [] := by
      unfold weightRaw
      cases hb : undelimitBlocks (fld₂ x) with
      | none => simp [frameAt, hb]
      | some bs =>
        simp only [frameLt, hb, decide_eq_false_iff_not, not_lt] at hlt
        simp [frameAt, hb, List.getElem?_eq_none hlt]
    simp only [h0, firstFrame_nil, afterFrame_nil, pos, neg,
      List.getD_eq_default _ _ (not_lt.mp hv)]
    exact ⟨rfl, rfl⟩

private theorem joinedRaw_eq {q Er : List Bool} {e : Entry} {E : List (ℕ × ℕ)}
    (hq : bitDecode q = some e) (hE : bitDecode Er = some E) :
    anyF joinedRaw q Er = joined E e := by
  obtain ⟨h₀, h₁, -⟩ := entry_fields hq
  refine anyF_decode hE fun g a hg => ?_
  obtain ⟨g₁, g₂⟩ := a
  obtain ⟨hg₁, hg₂⟩ := pair_fields hg
  simp only [joinedRaw, h₀, h₁, hg₁, hg₂]

private theorem parentRaw_eq {q w : List Bool} {e : Entry} {C : Certificate}
    (hq : bitDecode q = some e) (hw : bitDecode w = some C) :
    anyF parentRaw q w = hasParent C e := by
  obtain ⟨-, h₁, h₂, -⟩ := entry_fields hq
  refine anyF_decode hw fun f a hf => ?_
  obtain ⟨g₀, -, g₂, -⟩ := entry_fields hf
  simp only [parentRaw, h₁, h₂, g₀, g₂]

private theorem linkRaw_eq {x q f : List Bool} {W : List (ℕ × ℕ)} {e e' : Entry}
    (hW : bitDecode (fld₂ x) = some W) (hq : bitDecode q = some e) (hf : bitDecode f = some e') :
    linkRaw x q f = stepOk W e e' := by
  obtain ⟨h₀, -, -, h₃, h₄⟩ := entry_fields hq
  obtain ⟨g₀, -, -, g₃, g₄⟩ := entry_fields hf
  obtain ⟨w₁, w₂⟩ := weightRaw_eq hW (fld₀ f)
  have hne : f.isEmpty = false := List.isEmpty_eq_false_iff.mpr (entry_ne_nil hf)
  simp only [linkRaw, hne, h₀, h₃, h₄, g₀, g₃, g₄, w₁, w₂, stepOk, Bool.false_eq_true,
    ite_false]

private theorem linkRaw_last {x q : List Bool} {e : Entry} (hq : bitDecode q = some e) :
    linkRaw x q [] = decide (e.2.2.2.2 ≤ e.2.2.2.1) := by
  obtain ⟨-, -, -, h₃, h₄⟩ := entry_fields hq
  simp only [linkRaw, List.isEmpty_nil, ite_true, h₃, h₄, ← decide_not, not_lt]

private theorem all2_link {x : List Bool} {W : List (ℕ × ℕ)} (hW : bitDecode (fld₂ x) = some W) :
    ∀ {b : List Bool} {bs : List (List Bool)} {e : Entry} {C : Certificate},
      bitDecode b = some e → List.Forall₂ (fun b a => bitDecode (α := Entry) b = some a) bs C →
        ((b :: bs).zip (bs ++ [[]])).all (fun p => linkRaw x p.1 p.2) = chainOk W (e :: C)
  | b, [], e, [], hb, .nil => by
    simp [linkRaw_last hb, chainOk]
  | b, b' :: bs, e, e' :: C, hb, .cons hb' hrest => by
    rw [List.cons_append, List.zip_cons_cons, List.all_cons, all2_link hW hb' hrest]
    simp only [chainOk, linkRaw_eq hW hb hb']

private theorem checkRaw_eq {x w : List Bool} {i : MaximumWeightConnectedSubgraphInstance}
    {C : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some C) :
    checkRaw x w = check i C := by
  obtain ⟨n, E, W, b₁, b₂⟩ := i
  obtain ⟨hn, hE, hW, hb₁, hb₂⟩ := fields_of_decode hx
  obtain ⟨bs, rfl, hf⟩ := frames_of_decode hw
  cases hf with
  | nil =>
    have h : all2 linkRaw x ([].map delimit).flatten
        (afterFrame ([].map delimit).flatten ++ delimit []) = false := by
      have := all2_frames linkRaw x [] [[]]
      simpa using this
    simp only [List.map_nil, List.flatten_nil, afterFrame_nil, List.nil_append] at h
    simp [checkRaw, check, h]
  | @cons b e bs C hb hrest =>
    have hfirst : firstFrame ((b :: bs).map delimit).flatten = b := by
      simp [firstFrame_delimit]
    have hafter : afterFrame ((b :: bs).map delimit).flatten = (bs.map delimit).flatten := by
      simp [afterFrame_delimit]
    have hall2 : all2 linkRaw x ((b :: bs).map delimit).flatten
        (afterFrame ((b :: bs).map delimit).flatten ++ delimit []) = chainOk W (e :: C) := by
      rw [hafter, show (bs.map delimit).flatten ++ delimit [] = ((bs ++ [[]]).map delimit).flatten
        by simp, all2_frames]
      have hl : (b :: bs).length = (bs ++ [[]]).length := by simp
      rw [decide_eq_true hl, Bool.true_and]
      exact all2_link hW hb hrest
    obtain ⟨e₀, -, -, e₃, e₄⟩ := entry_fields hb
    obtain ⟨w₁, w₂⟩ := weightRaw_eq hW (fld₀ b)
    have hfr : firstRaw x b = firstOk W b₁ b₂ e := by
      simp only [firstRaw, firstOk, e₀, e₃, e₄, w₁, w₂, Option.some.inj hb₁,
        Option.some.inj hb₂]
    have hent : allF entryRaw (delimit x ++ ((b :: bs).map delimit).flatten)
        ((b :: bs).map delimit).flatten = (e :: C).all (entryOk n E (e :: C) e.1) := by
      refine allF_decode hw fun q a hq => ?_
      obtain ⟨q₀, -⟩ := entry_fields hq
      simp only [entryRaw, firstFrame_delimit, afterFrame_delimit, hfirst, q₀, e₀,
        Option.some.inj hn, parentRaw_eq hq hw, joinedRaw_eq hq hE, entryOk]
    simp only [checkRaw, check, hfirst, hall2, hfr, hent]


/-! ### Binary addition is polynomial-time to check -/

-- Glue for the running sums: no polynomial-time check of `a + b = c` on binary numbers exists
-- in the shared libraries yet. It is built like the comparison of `FrameLoop`, as a bounded
-- iteration of a step on raw bit strings that reads one bit of each number, least significant
-- first. Membership proofs for other problems with sums of binary numbers need the same check;
-- it is kept private here so that such proofs can later share one lemma.

open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)

private theorem bitsVal_eq (a : List Bool) :
    bitsVal a = (a.headD false).toNat + 2 * bitsVal a.tail := by
  cases a with
  | nil => rfl
  | cons b l => cases b <;> simp [bitsVal]; omega

-- The addition state `delimit a ++ delimit b ++ delimit c ++ [k, ok]`: the bits of `a`, `b` and
-- `c` still to read, least significant first, the carry `k`, and whether the bits of `c` read so
-- far are those of `a + b`.
private def stepA (s : List Bool) : List Bool :=
  let a := firstFrame s
  let b := firstFrame (afterFrame s)
  let c := firstFrame (afterFrame (afterFrame s))
  let v := afterFrame (afterFrame (afterFrame s))
  let x := a.headD false
  let y := b.headD false
  let k := v.headD false
  delimit a.tail ++ (delimit b.tail ++ (delimit c.tail ++
    [(x && y) || (x && k) || (y && k),
      v.tail.headD false && (c.headD false == ((x ^^ y) ^^ k))]))

private theorem add_bit (x y z k : Bool) (A B C : ℕ) (ok : Bool) :
    ((ok && (z == ((x ^^ y) ^^ k))) &&
        decide (A + B + ((x && y) || (x && k) || (y && k)).toNat = C)) =
      (ok && decide (x.toNat + 2 * A + (y.toNat + 2 * B) + k.toNat = z.toNat + 2 * C)) := by
  cases x <;> cases y <;> cases z <;> cases k <;> cases ok <;> simp <;> omega

private theorem stepA_iterate : ∀ (m : ℕ) (a b c : List Bool) (k ok : Bool),
    a.length ≤ m → b.length ≤ m → c.length ≤ m →
      ∃ k' ok', stepA^[m] (delimit a ++ (delimit b ++ (delimit c ++ [k, ok]))) =
          delimit [] ++ (delimit [] ++ (delimit [] ++ [k', ok'])) ∧
        (ok' && !k') = (ok && decide (bitsVal a + bitsVal b + k.toNat = bitsVal c)) := by
  intro m
  induction m with
  | zero =>
    intro a b c k ok ha hb hc
    rw [List.eq_nil_of_length_eq_zero (by omega : a.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : b.length = 0),
      List.eq_nil_of_length_eq_zero (by omega : c.length = 0)]
    refine ⟨k, ok, rfl, ?_⟩
    cases k <;> cases ok <;> simp [bitsVal]
  | succ m ih =>
    intro a b c k ok ha hb hc
    rw [Function.iterate_succ_apply]
    have hs : stepA (delimit a ++ (delimit b ++ (delimit c ++ [k, ok]))) =
        delimit a.tail ++ (delimit b.tail ++ (delimit c.tail ++
          [(a.headD false && b.headD false) || (a.headD false && k) || (b.headD false && k),
            ok && (c.headD false == ((a.headD false ^^ b.headD false) ^^ k))])) := by
      simp [stepA]
    rw [hs]
    obtain ⟨k', ok', h₁, h₂⟩ := ih a.tail b.tail c.tail
      ((a.headD false && b.headD false) || (a.headD false && k) || (b.headD false && k))
      (ok && (c.headD false == ((a.headD false ^^ b.headD false) ^^ k)))
      (by rw [List.length_tail]; omega) (by rw [List.length_tail]; omega)
      (by rw [List.length_tail]; omega)
    refine ⟨k', ok', h₁, ?_⟩
    rw [h₂, add_bit, bitsVal_eq a, bitsVal_eq b, bitsVal_eq c]

private theorem length_stepA (s : List Bool) : (stepA s).length ≤ s.length + 5 := by
  have h₁ := length_frames s
  have h₂ := length_frames (afterFrame s)
  have h₃ := length_frames (afterFrame (afterFrame s))
  simp only [stepA, List.length_append, length_delimit, List.length_tail, List.length_cons,
    List.length_nil]
  omega

private theorem polyBit {g : List Bool → Bool} (hg : IsPolyTime g) : IsPolyTime (fun x => [g x]) :=
  hg.comp isPolyTime_singleton

private theorem polyStepA : IsPolyTime stepA := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hv := (hA.comp hA).comp hA
  have hx := polyHead hF
  have hy := polyHead (hA.comp hF)
  have hz := polyHead ((hA.comp hA).comp hF)
  have hk := polyHead hv
  have hok := polyHead (hv.comp polyTail)
  have hcarry := combine Bool.or (combine Bool.or (combine Bool.and hx hy)
    (combine Bool.and hx hk)) (combine Bool.and hy hk)
  have hsum := combine (fun a b => a == b) hz
    (combine (fun a b => a ^^ b) (combine (fun a b => a ^^ b) hx hy) hk)
  exact polyPack (hF.comp polyTail) (polyPack ((hA.comp hF).comp polyTail)
    (polyPack (((hA.comp hA).comp hF).comp polyTail)
      (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend (polyBit hcarry)
        (polyBit (combine Bool.and hok hsum)))))

-- The addition check on `delimit a ++ delimit b ++ c`, after normalizing the three payloads.
private def addRun (s : List Bool) : List Bool :=
  let t := delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame s)) ++
    (delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame (afterFrame s))) ++
      (delimit (Cslib.Complexity.FramedCNF.normalizeNat (afterFrame (afterFrame s))) ++
        [false, true]))
  afterFrame (afterFrame (afterFrame (stepA^[(bitEncode t).length + 1] t)))

private theorem polyAddRun : IsPolyTime addRun := by
  have hN := Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat
  have hinit := polyPack (polyFirstFrame.comp hN)
    (polyPack ((polyAfterFrame.comp polyFirstFrame).comp hN)
      (polyPack ((polyAfterFrame.comp polyAfterFrame).comp hN)
        (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [false, true])))
  have hiter := IsPolyTime.iterate polyStepA 15 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_stepA t
    omega)
  exact (hinit.comp hiter).comp ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame)

private theorem bitsVal_normalizeNat (p : List Bool) :
    bitsVal (Cslib.Complexity.FramedCNF.normalizeNat p) = decodeNat p := by
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, bitsVal_encodeNat]

private theorem addRun_eq (s : List Bool) : ∃ k ok, addRun s = [k, ok] ∧
    (ok && !k) = decide (decodeNat (firstFrame s) + decodeNat (firstFrame (afterFrame s)) =
      decodeNat (afterFrame (afterFrame s))) := by
  simp only [addRun]
  generalize ha : Cslib.Complexity.FramedCNF.normalizeNat (firstFrame s) = a
  generalize hb : Cslib.Complexity.FramedCNF.normalizeNat (firstFrame (afterFrame s)) = b
  generalize hc : Cslib.Complexity.FramedCNF.normalizeNat (afterFrame (afterFrame s)) = c
  have hlen : (bitEncode (delimit a ++ (delimit b ++ (delimit c ++ [false, true])))).length =
      3 * (2 * a.length + 1 + (2 * b.length + 1 + (2 * c.length + 1 + 2))) := by
    rw [length_bitEncode_bits]; simp only [List.length_append, length_delimit]; rfl
  obtain ⟨k, ok, h₁, h₂⟩ := stepA_iterate
    ((bitEncode (delimit a ++ (delimit b ++ (delimit c ++ [false, true])))).length + 1)
    a b c false true (by omega) (by omega) (by omega)
  refine ⟨k, ok, ?_, ?_⟩
  · rw [h₁]; simp
  · rw [h₂, ← ha, ← hb, ← hc]; simp [bitsVal_normalizeNat]

private theorem polyNatAddRaw : IsPolyTime fun s => decide (decodeNat (firstFrame s) +
    decodeNat (firstFrame (afterFrame s)) = decodeNat (afterFrame (afterFrame s))) := by
  have h := combine (fun a b => b && !a) (polyHead polyAddRun) (polyHead (polyAddRun.comp polyTail))
  convert h using 2 with s
  obtain ⟨k, ok, h₁, h₂⟩ := addRun_eq s
  simp only [Function.comp_apply, h₁, List.headD_cons, List.tail_cons]
  exact h₂.symm

-- **Binary addition is polynomial-time to check**, on the values that `Computability.decodeNat`
-- gives three polynomial-time payloads.
private theorem polyNatAdd {a b c : List Bool → List Bool} (ha : IsPolyTime a)
    (hb : IsPolyTime b) (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have h := (polyPack ha (polyPack hb hc)).comp polyNatAddRaw
  simpa [Function.comp_def] using h

/-! ### The raw check is polynomial-time -/

private theorem polyFld₀ : IsPolyTime fld₀ := polyFirstFrame

private theorem polyFld₁ : IsPolyTime fld₁ := polyAfterFrame.comp polyFirstFrame

private theorem polyFld₂ : IsPolyTime fld₂ :=
  (polyAfterFrame.comp polyAfterFrame).comp polyFirstFrame

private theorem polyFld₃ : IsPolyTime fld₃ :=
  ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame

private theorem polyFld₄ : IsPolyTime fld₄ :=
  ((polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  -- On `delimit e ++ g`.
  have hJoined : IsPolyTime fun s => joinedRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp polyFld₀))
        (polyNatEq (hA.comp hA) (hF.comp polyFld₁)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp polyFld₁))
        (polyNatEq (hA.comp hA) (hF.comp polyFld₀)))
  -- On `delimit e ++ f`.
  have hParent : IsPolyTime fun s => parentRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatEq (hA.comp polyFld₀) (hF.comp polyFld₁))
      (polyNatLt (hA.comp polyFld₂) (hF.comp polyFld₂))
  -- On `delimit c ++ e`.
  have hEntry : IsPolyTime fun s => entryRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (polyNatLt (hA.comp polyFld₀) ((hF.comp hF).comp polyFld₀))
      (combine Bool.or (polyNatEq (hA.comp polyFld₀) (((hF.comp hA).comp hF).comp polyFld₀))
        (combine Bool.and (polyAnyF hParent hA (hF.comp hA))
          (polyAnyF hJoined hA ((hF.comp hF).comp polyFld₁))))
  -- On `delimit x ++ delimit e ++ f`.
  have hx := hF
  have he := hA.comp hF
  have hf := hA.comp hA
  have hw : IsPolyTime fun s => weightRaw (firstFrame s) (fld₀ (afterFrame (afterFrame s))) :=
    polyFrameAt (hf.comp polyFld₀) (hx.comp polyFld₂)
  have hLink : IsPolyTime fun s =>
      linkRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyIteB (hf.comp polyIsEmpty)
      (polyNotB (polyNatLt (he.comp polyFld₃) (he.comp polyFld₄)))
      (combine Bool.and (combine Bool.and (polyNatLt (he.comp polyFld₀) (hf.comp polyFld₀))
          (polyNatAdd (he.comp polyFld₃) (hw.comp hF) (hf.comp polyFld₃)))
        (polyNatAdd (he.comp polyFld₄) (hw.comp hA) (hf.comp polyFld₄)))
  -- The first entry.
  have hw₀ : IsPolyTime fun s => weightRaw (X s) (fld₀ (firstFrame (W s))) :=
    polyFrameAt ((hW.comp hF).comp polyFld₀) (hX.comp polyFld₂)
  have hFirst : IsPolyTime fun s => firstRaw (X s) (firstFrame (W s)) :=
    combine Bool.and
      (polyNatAdd (hX.comp polyFld₄) (hw₀.comp hF) ((hW.comp hF).comp polyFld₃))
      (polyNatAdd (hX.comp polyFld₃) (hw₀.comp hA) ((hW.comp hF).comp polyFld₄))
  exact combine Bool.and (combine Bool.and hFirst
      (polyAll2 hLink hX hW (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
        (hW.comp hA) (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst (delimit [])))))
    (polyAllF hEntry (polyPack hX hW) hW)

/-! ### Well-formedness through GRAPH COLORING -/

-- Glue that delegates the well-formedness of the edge list to the sparse GRAPH COLORING
-- verifier: a raw instance `(n, E, W, B₁, B₂)` goes to the raw instance `(n, E, n)` of GRAPH
-- COLORING, which is a yes-instance exactly when the edge list is well formed, since every graph
-- on `n` vertices is `n`-colorable. Sibling membership proofs for problems on graphs given as
-- `(n, E, …)` repeat this glue, which is kept private here so that they can later share one
-- lemma.

-- The raw GRAPH COLORING instance `(n, E, n)` of a raw instance `(n, E, W, B₁, B₂)`.
private def reduce (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

private theorem polyReduce : IsPolyTime reduce :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)

private theorem decode_delimit_append {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (p r : List Bool) :
    bitDecode (α := α × β) (delimit p ++ r) =
      (bitDecode (α := α) p).bind fun a => (bitDecode (α := β) r).map fun b => (a, b) := by
  change (match undelimit (delimit p ++ r) with
    | none => none
    | some (p, r) => match bitDecode (α := α) p, bitDecode (α := β) r with
      | some a, some b => some (a, b)
      | _, _ => none) = _
  rw [undelimit_delimit]
  dsimp only
  cases bitDecode (α := α) p <;> cases bitDecode (α := β) r <;> rfl

private theorem reduce_decode {x : List Bool} {i : MaximumWeightConnectedSubgraphInstance}
    (hx : bitDecode x = some i) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (reduce x) = some (i.1, i.2.1, i.1) := by
  obtain ⟨n, E, rest⟩ := i
  obtain ⟨p, r, rfl, hp, hr⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hx
  obtain ⟨q, t, rfl, hq, -⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hr
  simp only [reduce, firstFrame_delimit, afterFrame_delimit]
  rw [decode_delimit_append, hp, decode_delimit_append, hq, hp]
  rfl

private theorem length_reduce_le (x : List Bool) : (reduce x).length ≤ 2 * x.length + 2 := by
  have h₁ := length_frames x
  have h₂ := length_frames (afterFrame x)
  simp only [reduce, List.length_append, length_delimit]
  omega

-- A well-formed edge list gives a yes-instance of GRAPH COLORING.
private theorem gc_complete {x : List Bool} {i : MaximumWeightConnectedSubgraphInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) :
    GraphColoring.graphColoringDec (reduce x) = true := by
  classical
  unfold GraphColoring.graphColoringDec
  rw [reduce_decode hx]
  simp only [decide_eq_true_eq]
  refine ⟨hw.1, ?_⟩
  unfold GraphColoring.GraphColoringFeasible
  simpa using (GraphColoring.Graph (i.1, i.2.1, i.1)).colorable_of_fintype

-- A passing certificate of GRAPH COLORING gives a well-formed edge list.
private theorem gc_sound {x w : List Bool} {i : MaximumWeightConnectedSubgraphInstance}
    (hx : bitDecode x = some i)
    (h : GraphColoring.Verification.gcCheck (reduce x) w = true) :
    GraphColoring.WellFormed (i.1, i.2.1, i.1) := by
  unfold GraphColoring.Verification.gcCheck at h
  rw [reduce_decode hx] at h
  cases hw : bitDecode (α := List (ℕ × ℕ)) w with
  | none =>
    rw [hw] at h
    exact absurd h (by simp)
  | some cs =>
    rw [hw] at h
    exact (GraphColoring.Verification.sound h).1

/-! ### The verifier -/

-- The check of the entries: the instance and the certificate decode, there is one weight per
-- vertex, and `checkRaw` passes.
private def entriesVerify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := MaximumWeightConnectedSubgraphInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && frameCountEq (fld₀ q.1) (fld₂ q.1) &&
    checkRaw q.1 q.2

private theorem polyEntriesVerify : IsPolyTime entriesVerify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hpair : PolyDecodable (ℕ × ℕ) := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hinst : PolyDecodable MaximumWeightConnectedSubgraphInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod (polyDecodable_list hpair)
      (polyDecodable_prod (polyDecodable_list hpair) hpair))
  have hcert : PolyDecodable Certificate :=
    polyDecodable_list (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat hpair)))
  have h := combine Bool.and (combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW))
    (polyFrameCountEq (hX.comp polyFld₀) (hX.comp polyFld₂))) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, entriesVerify]

-- The verifier: the first frame of the certificate is a certificate of GRAPH COLORING for
-- `(n, E, n)`, and the rest is the list of entries.
private def verify (q : List Bool × List Bool) : Bool :=
  GraphColoring.Verification.gcCheck (reduce q.1) (firstFrame q.2) &&
    entriesVerify (q.1, afterFrame q.2)

-- Mapping the second component of an encoded pair is polynomial-time.
private theorem polySnd {g : List Bool → List Bool} (hg : IsPolyTime g) :
    IsPolyTime fun q : List Bool × List Bool => (q.1, g q.2) :=
  (isPolyTime_swap.comp hg.map_fst).comp isPolyTime_swap

private theorem polyVerify : IsPolyTime verify :=
  Cslib.Complexity.PolynomialEncoding.StreamScan.polyCombinePair
    ((polyReduce.map_fst.comp (polySnd polyFirstFrame)).comp
      GraphColoring.Verification.isPolyTime_gcCheck)
    ((polySnd polyAfterFrame).comp polyEntriesVerify)


/-! ### The certificate is short -/

private theorem size_decodeNat_le (p : List Bool) : (decodeNat p).size ≤ p.length + 1 := by
  rw [← BinaryNatEncoding.length_encodeNat,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p

-- Each weight part of a decoded list of weights has at most as many bits as the raw list.
private theorem size_weight_le {r : List Bool} {W : List (ℕ × ℕ)} (hW : bitDecode r = some W)
    (v : ℕ) : (pos W v).size ≤ r.length ∧ (neg W v).size ≤ r.length := by
  have hpart : ∀ q (a : ℕ × ℕ), bitDecode q = some a → a.1.size ≤ q.length ∧
      a.2.size ≤ q.length := by
    intro q a hq
    obtain ⟨p, t, rfl, hp, ht⟩ := Cslib.Complexity.PolynomialEncoding.decoded_pair_parts hq
    have h₁ := size_decodeNat_le p
    have h₂ := size_decodeNat_le t
    rw [Option.some.inj hp] at h₁
    rw [Option.some.inj ht] at h₂
    simp only [List.length_append, length_delimit]
    omega
  have h₁ := sum_le_of_decode (fun a : ℕ × ℕ => a.1.size) (fun q a hq => (hpart q a hq).1) hW
  have h₂ := sum_le_of_decode (fun a : ℕ × ℕ => a.2.size) (fun q a hq => (hpart q a hq).2) hW
  by_cases hv : v < W.length
  · have hm : W[v] ∈ W := List.getElem_mem hv
    simp only [pos, neg, List.getD_eq_getElem _ _ hv]
    exact ⟨(List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ × ℕ => a.1.size) hm)).trans h₁,
      (List.le_sum_of_mem (List.mem_map_of_mem (f := fun a : ℕ × ℕ => a.2.size) hm)).trans h₂⟩
  · simp [pos, neg, List.getElem?_eq_none (not_lt.mp hv)]

private theorem length_encode_list_le {α : Type} [BitstringEncoding α] (m : ℕ) :
    ∀ C : List α, (∀ e ∈ C, (bitEncode e).length ≤ m) →
      (bitEncode C).length ≤ C.length * (2 * m + 1)
  | [], _ => by simp only [List.length_nil, Nat.zero_mul]; rfl
  | e :: C, h => by
    have he := h e List.mem_cons_self
    have hC := length_encode_list_le m C fun f hf => h f (List.mem_cons_of_mem _ hf)
    change (delimit (bitEncode e) ++ bitEncode C).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons, Nat.add_mul]
    omega

private theorem two_pow_ge (L : ℕ) : L + 2 ≤ 2 ^ (L + 1) := by
  induction L with
  | zero => decide
  | succ L ih => rw [pow_succ]; omega

private theorem length_certificate_le {x : List Bool} {i : MaximumWeightConnectedSubgraphInstance}
    (hx : bitDecode x = some i) (hw : WellFormed i) {C : Certificate} (hlen : C.length ≤ i.1)
    (hb : ∀ e ∈ C, e.1 < i.1 ∧ e.2.1 < i.1 ∧ e.2.2.1 < i.1)
    (hs : ∀ e ∈ C, e.2.2.2.1 ≤ i.2.2.2.2 + ((C.map Prod.fst).map (pos i.2.2.1)).sum ∧
      e.2.2.2.2 ≤ i.2.2.2.1 + ((C.map Prod.fst).map (neg i.2.2.1)).sum) :
    (bitEncode C).length ≤ x.length * (24 * x.length + 27) := by
  obtain ⟨n, E, W, b₁, b₂⟩ := i
  obtain ⟨hn, -, hW, hb₁, hb₂⟩ := fields_of_decode hx
  dsimp only at hlen hb hs
  have f₁ := length_frames x
  have f₂ := length_frames (afterFrame x)
  have f₃ := length_frames (afterFrame (afterFrame x))
  have f₄ := length_frames (afterFrame (afterFrame (afterFrame x)))
  have hl₂ : (fld₂ x).length ≤ x.length := by simp only [fld₂]; omega
  have hnL : n ≤ x.length := by
    have h := (Cslib.Complexity.PolynomialEncoding.decoded_list_length_le hW).trans hl₂
    have hWn : W.length = n := hw.2
    omega
  have hns : n.size ≤ x.length + 1 := by
    have := size_decodeNat_le (fld₀ x)
    rw [Option.some.inj hn] at this
    simp only [fld₀] at this
    omega
  have hb₁s : b₁ < 2 ^ (x.length + 1) := by
    have := size_decodeNat_le (fld₃ x)
    rw [Option.some.inj hb₁] at this
    exact Nat.size_le.mp (by simp only [fld₃] at this; omega)
  have hb₂s : b₂ < 2 ^ (x.length + 1) := by
    have := size_decodeNat_le (fld₄ x)
    rw [Option.some.inj hb₂] at this
    exact Nat.size_le.mp (by simp only [fld₄] at this; omega)
  have hsum : ∀ f : ℕ → ℕ, (∀ v, (f v).size ≤ (fld₂ x).length) →
      ((C.map Prod.fst).map f).sum ≤ x.length * 2 ^ x.length := by
    intro f hf
    have h := List.sum_le_length_nsmul ((C.map Prod.fst).map f) (2 ^ x.length) fun a ha => by
      obtain ⟨v, -, rfl⟩ := List.mem_map.mp ha
      exact (Nat.size_le.mp ((hf v).trans hl₂)).le
    simp only [List.length_map, smul_eq_mul] at h
    exact h.trans (Nat.mul_le_mul_right _ (hlen.trans hnL))
  have hpow : x.length * 2 ^ x.length + 2 ^ (x.length + 1) ≤ 2 ^ (2 * x.length + 1) := by
    have h := Nat.mul_le_mul_right (2 ^ x.length) (two_pow_ge x.length)
    rw [← pow_add, show x.length + 1 + x.length = 2 * x.length + 1 by ring] at h
    rw [pow_succ]
    nlinarith
  have hentry : ∀ e ∈ C, (bitEncode e).length ≤ 12 * x.length + 13 := by
    intro e he
    obtain ⟨hv, hp, hd⟩ := hb e he
    obtain ⟨hA, hB⟩ := hs e he
    have hA' : e.2.2.2.1.size ≤ 2 * x.length + 1 := Nat.size_le.mpr (by
      have := hsum (pos W) fun v => (size_weight_le hW v).1
      omega)
    have hB' : e.2.2.2.2.size ≤ 2 * x.length + 1 := Nat.size_le.mpr (by
      have := hsum (neg W) fun v => (size_weight_le hW v).2
      omega)
    have hv' := Nat.size_le_size hv.le
    have hp' := Nat.size_le_size hp.le
    have hd' := Nat.size_le_size hd.le
    obtain ⟨v, p, d, A, B⟩ := e
    change (delimit (bitEncode v) ++ (delimit (bitEncode p) ++ (delimit (bitEncode d) ++
      (delimit (bitEncode A) ++ bitEncode B)))).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    dsimp only at hA' hB' hv' hp' hd'
    omega
  have h := length_encode_list_le _ C hentry
  exact h.trans (Nat.mul_le_mul (hlen.trans hnL) (by omega))

/-- **MAXIMUM WEIGHT CONNECTED SUBGRAPH belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem maximumWeightConnectedSubgraph_mem_NP :
    maximumWeightConnectedSubgraphDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 300 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := MaximumWeightConnectedSubgraphInstance) x with
  | none =>
    simp [maximumWeightConnectedSubgraphDec, hx, verify, entriesVerify]
  | some i =>
    obtain ⟨n, E, W, b₁, b₂⟩ := i
    obtain ⟨hn, -, hW, -, -⟩ := fields_of_decode hx
    simp only [maximumWeightConnectedSubgraphDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w₁, hw₁, hg⟩ :=
        (GraphColoring.Verification.graphColoringDec_iff (reduce x)).1 (gc_complete hx hw)
      obtain ⟨C, hC, hlen, hb, hs⟩ := check_complete hf
      refine ⟨delimit w₁ ++ bitEncode C, ?_, ?_⟩
      · have hc := length_certificate_le hx hw hlen hb hs
        have hr := length_reduce_le x
        rw [GraphColoring.Verification.eval_witnessBound] at hw₁
        have hw₁' : w₁.length ≤ 15 * (2 * x.length + 3) ^ 2 :=
          hw₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
        simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        nlinarith
      · have hcount : frameCountEq (fld₀ x) (fld₂ x) = true := by
          rw [frameCountEq_decode hW, Option.some.inj hn]
          simpa using hw.2
        simp [verify, entriesVerify, hg, hx, checkRaw_eq hx (bitDecode_bitEncode C), hC, hcount]
    · rintro ⟨w, -, hv⟩
      simp only [verify, entriesVerify, Bool.and_eq_true] at hv
      obtain ⟨hg, ⟨⟨-, hwd⟩, hcount⟩, hc⟩ := hv
      have hwf : WellFormed (n, E, W, b₁, b₂) := by
        refine ⟨gc_sound hx hg, ?_⟩
        rw [frameCountEq_decode hW, Option.some.inj hn] at hcount
        simpa using hcount
      obtain ⟨C, hC⟩ := Option.isSome_iff_exists.1 hwd
      rw [checkRaw_eq hx hC] at hc
      exact ⟨hwf, check_sound hwf hc⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph
