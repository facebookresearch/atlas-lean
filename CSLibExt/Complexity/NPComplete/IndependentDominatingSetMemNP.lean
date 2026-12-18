/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.IndependentDominatingSetDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Membership
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.BinaryCspVerify
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# INDEPENDENT DOMINATING SET belongs to NP

This module proves `independentDominatingSet_mem_NP`. A certificate for an instance `(n, E, K)`
has two parts.

* A certificate of GRAPH COLORING for the instance `(n, E, n)`, checked by the verifier
  `GraphColoring.Verification.gcCheck`. INDEPENDENT DOMINATING SET and GRAPH COLORING define
  well-formed edge lists alike, and every graph on `n` vertices is `n`-colorable, so `(n, E, n)` is
  a yes-instance of GRAPH COLORING exactly when `(n, E, K)` is well formed (`gc_complete`,
  `gc_sound`).
* A list `D` of the vertices outside the set, in increasing order, and a list `W` with one entry
  for each entry of `D`. The check `check` asks that the entries of `D` increase and stay below
  `n`, that each entry of `D` and its entry of `W` are the endpoints of an edge, that no entry of
  `W` is in `D`, that every edge has an endpoint in `D`, and that `n - |D| ≤ K`. On a well-formed
  instance the vertices outside `D` then form an independent dominating set of `n - |D|` vertices
  (`check_sound`). A vertex outside a dominating set lies on an edge, so the list `D` of a feasible
  instance has at most `2 |E|` entries and the certificate is short (`check_complete`).

`checkRaw` reads the check on the raw input with the loops over frames of
`Cslib.Complexity.PolynomialEncoding.FrameLoop`. The order of `D` is checked entry by entry against
the list of its later entries followed by `n`, and the bound by counting `n` down once for each
entry of `D` (`countdown`). The vertex count and the bound are only compared, never unrolled, so the
certificate stays short when `n` is large and most vertices are isolated.

Source: derived here.
-/

namespace MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (scan polyScan polyAppend polyDelimit)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### Well-formedness through GRAPH COLORING

INDEPENDENT DOMINATING SET has the instances and the well-formedness of GRAPH COLORING, and every
graph on `n` vertices is `n`-colorable. So an instance `(n, E, K)` is well formed exactly when
`(n, E, n)` is a yes-instance of GRAPH COLORING, whose certificates `gcCheck` checks. Sibling
membership proofs for problems on the instances of GRAPH COLORING carry the same private glue
(`reduce`, `reduce_decode`, `gc_complete`, `gc_sound`), which could become one shared lemma.
-/

-- The raw GRAPH COLORING instance `(n, E, n)` of a raw instance `(n, E, K)`.
private def reduce (x : List Bool) : List Bool :=
  delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++ firstFrame x)

private theorem polyReduce : IsPolyTime reduce :=
  polyPack polyFirstFrame (polyPack (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)

-- Decoding a pair whose first field is framed.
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

private theorem reduce_decode {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := IndependentDominatingSetInstance) x = some (n, E, K)) :
    bitDecode (α := GraphColoring.GraphColoringInstance) (reduce x) = some (n, E, n) := by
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

-- A well-formed instance gives a yes-instance of GRAPH COLORING.
private theorem gc_complete {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := IndependentDominatingSetInstance) x = some (n, E, K))
    (hw : WellFormed (n, E, K)) : GraphColoring.graphColoringDec (reduce x) = true := by
  classical
  unfold GraphColoring.graphColoringDec
  rw [reduce_decode hx]
  simp only [decide_eq_true_eq]
  refine ⟨hw, ?_⟩
  unfold GraphColoring.GraphColoringFeasible
  simpa using (GraphColoring.Graph (n, E, n)).colorable_of_fintype

-- A passing certificate of GRAPH COLORING gives a well-formed instance.
private theorem gc_sound {x w : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := IndependentDominatingSetInstance) x = some (n, E, K))
    (h : GraphColoring.Verification.gcCheck (reduce x) w = true) : WellFormed (n, E, K) := by
  unfold GraphColoring.Verification.gcCheck at h
  rw [reduce_decode hx] at h
  cases hw : bitDecode (α := List (ℕ × ℕ)) w with
  | none =>
    rw [hw] at h
    exact absurd h (by simp)
  | some cs =>
    rw [hw] at h
    exact (GraphColoring.Verification.sound h).1

/-! ### The check on decoded instances -/

-- The certificate: the vertices outside the set, in increasing order, and for each of them a
-- neighbour in the set.
private abbrev Certificate := List ℕ × List ℕ

-- The vertex `v` is an entry of the list `D`.
private def inList (D : List ℕ) (v : ℕ) : Bool := D.any fun d => decide (d = v)

-- The edge list `E` has the edge `(u, v)` or the edge `(v, u)`.
private def joins (E : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  E.any fun e => (decide (e.1 = u) && decide (e.2 = v)) || (decide (e.1 = v) && decide (e.2 = u))

-- The check of a certificate `(D, W)` against a decoded instance `(n, E, K)`.
private def check (i : IndependentDominatingSetInstance) (T : Certificate) : Bool :=
  ((T.1.zip (T.1 ++ [i.1]).tail).all fun p => decide (p.1 < p.2)) &&
    (decide (T.1.length = T.2.length) &&
      (T.1.zip T.2).all fun p => joins i.2.1 p.1 p.2 && !inList T.1 p.2) &&
    i.2.1.all (fun e => inList T.1 e.1 || inList T.1 e.2) &&
    decide (i.1 - T.1.length ≤ i.2.2)

private theorem inList_iff {D : List ℕ} {v : ℕ} : inList D v = true ↔ v ∈ D := by
  simp [inList]

private theorem joins_iff {E : List (ℕ × ℕ)} {u v : ℕ} :
    joins E u v = true ↔ (u, v) ∈ E ∨ (v, u) ∈ E := by
  simp only [joins, List.any_eq_true, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a, b⟩, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl he
    · exact Or.inr he
  · rintro (h | h)
    · exact ⟨_, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, h, Or.inr ⟨rfl, rfl⟩⟩

private theorem adj_iff {n K : ℕ} {E : List (ℕ × ℕ)} {u v : Fin n} :
    (Graph (n, E, K)).Adj u v ↔ u ≠ v ∧ ((u.val, v.val) ∈ E ∨ (v.val, u.val) ∈ E) :=
  Iff.rfl

-- Consecutive entries of a list increase exactly when the list is a chain for `<`.
private theorem zip_tail_iff : ∀ l : List ℕ,
    ((l.zip l.tail).all fun p => decide (p.1 < p.2)) = true ↔ l.IsChain (· < ·)
  | [] => by simp
  | [a] => by simp
  | a :: b :: l => by
    rw [List.isChain_cons_cons, ← zip_tail_iff (b :: l)]
    simp

-- The order check on `D` and `n`: `D` followed by `n` increases.
private theorem sorted_iff (D : List ℕ) (n : ℕ) :
    ((D.zip (D ++ [n]).tail).all fun p => decide (p.1 < p.2)) = true ↔
      (D ++ [n]).Pairwise (· < ·) := by
  have hl : D.length = (D ++ [n]).tail.length := by simp
  have h := List.zip_append (r₁ := [n]) (r₂ := ([] : List ℕ)) hl
  rw [List.append_nil, List.zip_nil_right, List.append_nil] at h
  rw [← h, zip_tail_iff, List.isChain_iff_pairwise]

-- For a finite set `F` of numbers below `n`, there are `n - |F|` vertices `v < n` outside `F`.
private theorem card_filter_not_mem {n : ℕ} {F : Finset ℕ} (hF : ∀ x ∈ F, x < n) :
    (Finset.univ.filter fun v : Fin n => v.val ∉ F).card = n - F.card := by
  have h₁ := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun v : Fin n => v.val ∈ F)
  have h₂ : (Finset.univ.filter fun v : Fin n => v.val ∈ F).card = F.card := by
    apply Finset.card_bij (fun v _ => v.val)
    · intro v hv
      simpa using hv
    · intro a _ b _ h
      exact Fin.ext h
    · intro x hx
      exact ⟨⟨x, hF x hx⟩, by simpa using hx, rfl⟩
  simp only [Finset.card_univ, Fintype.card_fin] at h₁
  omega

-- **Soundness.** On a well-formed instance, a passing certificate gives an independent dominating
-- set of at most `K` vertices: the vertices outside `D`.
private theorem check_sound {i : IndependentDominatingSetInstance} {T : Certificate}
    (hw : WellFormed i) (h : check i T = true) : IndependentDominatingSetFeasible i := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨D, W⟩ := T
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨⟨⟨hsort, hlen, hwit⟩, hcov⟩, hK⟩ := h
  obtain ⟨hD, -, hlt⟩ := List.pairwise_append.mp ((sorted_iff D n).mp hsort)
  have hnd : D.Nodup := hD.imp fun h => h.ne
  have hlt' : ∀ d ∈ D, d < n := fun d hd => hlt d hd n (List.mem_singleton_self n)
  rw [decide_eq_true_eq] at hlen hK
  rw [List.all_eq_true] at hwit hcov
  let S : Finset (Fin n) := Finset.univ.filter fun v => v.val ∉ D.toFinset
  have hS : ∀ v : Fin n, v ∈ S ↔ v.val ∉ D := by
    intro v
    simp [S]
  refine ⟨S, ?_, fun v => ?_, fun u hu v hv _ hadj => ?_⟩
  · have hc := card_filter_not_mem (n := n) (F := D.toFinset)
      fun x hx => hlt' x (List.mem_toFinset.mp hx)
    rw [List.toFinset_card_of_nodup hnd] at hc
    change (Finset.univ.filter fun v : Fin n => v.val ∉ D.toFinset).card ≤ K
    omega
  · by_cases hv : v.val ∈ D
    · right
      -- The entry of `W` beside `v` is a neighbour of `v` outside `D`.
      obtain ⟨p, hp, hpv⟩ : ∃ p ∈ D.zip W, p.1 = v.val := by
        rw [← List.map_fst_zip (le_of_eq hlen)] at hv
        exact List.mem_map.mp hv
      have hc := hwit p hp
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at hc
      obtain ⟨hj, hn⟩ := hc
      have hpD : p.2 ∉ D := fun h => by
        rw [← inList_iff] at h
        rw [h] at hn
        exact Bool.noConfusion hn
      have hj' := joins_iff.mp hj
      have hun : p.2 < n ∧ p.2 ≠ p.1 := by
        rcases hj' with he | he
        · exact ⟨(hw.2 _ he).2.1, fun h => (hw.2 _ he).2.2.1 h.symm⟩
        · exact ⟨(hw.2 _ he).1, (hw.2 _ he).2.2.1⟩
      refine ⟨⟨p.2, hun.1⟩, (hS _).mpr hpD, adj_iff.mpr ⟨fun h => hun.2 ?_, ?_⟩⟩
      · exact (congrArg Fin.val h).trans hpv.symm
      · rw [← hpv]
        exact hj'.symm
    · exact Or.inl ((hS v).mpr hv)
  · rw [hS] at hu hv
    obtain ⟨-, he | he⟩ := adj_iff.mp hadj
    · have hc := hcov _ he
      simp only [Bool.or_eq_true, inList_iff] at hc
      rcases hc with hc | hc
      · exact hu hc
      · exact hv hc
    · have hc := hcov _ he
      simp only [Bool.or_eq_true, inList_iff] at hc
      rcases hc with hc | hc
      · exact hv hc
      · exact hu hc

-- **Completeness.** On a well-formed instance, an independent dominating set of at most `K`
-- vertices gives a passing certificate: the vertices outside the set in increasing order, each
-- with a neighbour in the set. A vertex outside the set lies on an edge, so there are at most
-- `2 |E|` of them.
private theorem check_complete {i : IndependentDominatingSetInstance} (hw : WellFormed i)
    (hf : IndependentDominatingSetFeasible i) :
    ∃ T : Certificate, check i T = true ∧ T.1.length ≤ 2 * i.2.1.length ∧
      T.2.length = T.1.length ∧ (∀ v ∈ T.1, v < i.1) ∧ ∀ v ∈ T.2, v < i.1 := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨S, hSK, hdom, hind⟩ := hf
  dsimp only at hSK
  -- The vertices of the set, as numbers.
  let S' : Finset ℕ := S.map Fin.valEmbedding
  have hS' : ∀ v (hv : v < n), v ∈ S' ↔ (⟨v, hv⟩ : Fin n) ∈ S := by
    intro v hv
    simp only [S', Finset.mem_map, Fin.valEmbedding_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact hu
    · intro h
      exact ⟨_, h, rfl⟩
  -- The vertices outside the set, in increasing order.
  let D : List ℕ := (List.range n).filter fun v => decide (v ∉ S')
  have hmemD : ∀ v, v ∈ D ↔ v < n ∧ v ∉ S' := by
    intro v
    simp [D, List.mem_filter, List.mem_range]
  have hex : ∀ v (hv : v < n), v ∉ S' →
      ∃ u : Fin n, u ∈ S ∧ (Graph (n, E, K)).Adj u ⟨v, hv⟩ := by
    intro v hv hvS
    rcases hdom ⟨v, hv⟩ with h | h
    · exact absurd ((hS' v hv).mpr h) hvS
    · exact h
  -- A neighbour in the set of each vertex outside it, and `0` for any other number.
  let dom : ℕ → ℕ := fun v => if h : v < n ∧ v ∉ S' then (hex v h.1 h.2).choose.val else 0
  have hdomspec : ∀ v (h : v < n ∧ v ∉ S'), ∃ u : Fin n, dom v = u.val ∧ u ∈ S ∧
      (Graph (n, E, K)).Adj u ⟨v, h.1⟩ := by
    intro v h
    exact ⟨_, by simp only [dom, dite_eq_left h], (hex v h.1 h.2).choose_spec.1,
      (hex v h.1 h.2).choose_spec.2⟩
  -- A vertex outside the set is an endpoint of an edge.
  have hend : ∀ v ∈ D, v ∈ E.map Prod.fst ++ E.map Prod.snd := by
    intro v hv
    obtain ⟨u, -, -, hadj⟩ := hdomspec v ((hmemD v).mp hv)
    obtain ⟨-, he | he⟩ := adj_iff.mp hadj
    · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, he, rfl⟩)
    · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, he, rfl⟩)
  have hDnd : D.Nodup := List.nodup_range.filter _
  refine ⟨(D, D.map dom), ?_, ?_, List.length_map _, fun v hv => ((hmemD v).mp hv).1, ?_⟩
  · simp only [check, Bool.and_eq_true]
    refine ⟨⟨⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · rw [sorted_iff]
      refine List.pairwise_append.mpr ⟨List.pairwise_lt_range.filter _,
        List.pairwise_singleton _ _, fun a ha b hb => ?_⟩
      rw [List.mem_singleton] at hb
      rw [hb]
      exact ((hmemD a).mp ha).1
    · simp
    · rw [List.all_eq_true, ← List.map_prod_left_eq_zip]
      intro p hp
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hp
      obtain ⟨u, hu, huS, hadj⟩ := hdomspec d ((hmemD d).mp hd)
      have huD : u.val ∉ D := fun h => ((hmemD _).mp h).2 ((hS' _ u.isLt).mpr huS)
      simp only [Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true]
      refine ⟨joins_iff.mpr ?_, ?_⟩
      · obtain ⟨-, he | he⟩ := adj_iff.mp hadj
        · exact Or.inr (hu ▸ he)
        · exact Or.inl (hu ▸ he)
      · rw [hu]
        cases h : inList D u.val with
        | false => rfl
        | true => exact absurd (inList_iff.mp h) huD
    · rw [List.all_eq_true]
      intro e he
      simp only [Bool.or_eq_true, inList_iff]
      by_contra hc
      rw [not_or] at hc
      obtain ⟨h₁, h₂, hne, -⟩ := hw.2 e he
      have hm₁ : (⟨e.1, h₁⟩ : Fin n) ∈ S := by
        rw [← hS']
        by_contra h
        exact hc.1 ((hmemD _).mpr ⟨h₁, h⟩)
      have hm₂ : (⟨e.2, h₂⟩ : Fin n) ∈ S := by
        rw [← hS']
        by_contra h
        exact hc.2 ((hmemD _).mpr ⟨h₂, h⟩)
      refine hind _ hm₁ _ hm₂ (fun h => hne (congrArg Fin.val h)) (adj_iff.mpr ⟨fun h => hne
        (congrArg Fin.val h), Or.inl ?_⟩)
      exact he
    · rw [decide_eq_true_eq]
      -- `D` lists the `n - |S|` vertices outside the set.
      have hlen : D.length + ((List.range n).filter fun v => decide (v ∈ S')).length = n := by
        have h := List.length_eq_length_filter_add (l := List.range n) fun v => decide (v ∈ S')
        rw [List.length_range] at h
        have hfl : ((List.range n).filter fun v => !decide (v ∈ S')) = D := by
          simp only [D, decide_not]
        rw [hfl] at h
        omega
      have hcard : ((List.range n).filter fun v => decide (v ∈ S')).length = S.card := by
        have hnd : ((List.range n).filter fun v => decide (v ∈ S')).Nodup :=
          List.nodup_range.filter _
        rw [← List.toFinset_card_of_nodup hnd, ← Finset.card_map Fin.valEmbedding]
        congr 1
        ext v
        simp only [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq]
        constructor
        · rintro ⟨hv, hvS⟩
          exact hvS
        · intro hvS
          refine ⟨?_, hvS⟩
          obtain ⟨u, -, rfl⟩ := Finset.mem_map.mp hvS
          exact u.isLt
      omega
  · exact (hDnd.subperm hend).length_le.trans (by simp; omega)
  · intro v hv
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hv
    obtain ⟨u, hu, -, -⟩ := hdomspec d ((hmemD d).mp hd)
    rw [hu]
    exact u.isLt

/-! ### The check on raw bit strings -/

-- Entries `d < d'` of two lists, read on `delimit c ++ delimit d ++ d'`.
private def ltRaw (_ d d' : List Bool) : Bool := decide (decodeNat d < decodeNat d')

-- An entry `d` of a list equal to `v`, read on `delimit v ++ d`.
private def eqRaw (v d : List Bool) : Bool := decide (decodeNat d = decodeNat v)

-- An edge `e` with the endpoints `u` and `v`, read on `delimit (delimit u ++ v) ++ e`.
private def joinsRaw (c e : List Bool) : Bool :=
  (decide (decodeNat (firstFrame e) = decodeNat (firstFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (afterFrame c))) ||
    (decide (decodeNat (firstFrame e) = decodeNat (afterFrame c)) &&
      decide (decodeNat (afterFrame e) = decodeNat (firstFrame c)))

-- An entry `d` of `D` and its entry `u` of `W`, read on
-- `delimit (delimit E ++ D) ++ delimit d ++ u`: `d` and `u` are the endpoints of an edge of `E`,
-- and `u` is not in `D`.
private def witnessRaw (c d u : List Bool) : Bool :=
  anyF joinsRaw (delimit d ++ u) (firstFrame c) && !anyF eqRaw u (afterFrame c)

-- An edge `e` with an endpoint in `D`, read on `delimit D ++ e`.
private def coverRaw (D e : List Bool) : Bool :=
  anyF eqRaw (firstFrame e) D || anyF eqRaw (afterFrame e) D

/-! ### Counting a binary number down along a list of frames

The countdown on `delimit j ++ xs` subtracts the number of frames of `xs` from the number that `j`
encodes. It is adapted from the private countdown `walk` of `FrameLoop.lean`
(`Cslib.Complexity.PolynomialEncoding.FrameLoop`), which `frameAt` uses. Sibling membership proofs
that compare a count of entries with a binary number carry the same private glue, which could become
one shared lemma.
-/

open Cslib.Complexity.Karp.CspVerify (decBits decBits_encodeNat)

-- The predecessor `decBits` is a finite-state scan that holds back one bit.
private def decStep : Fin 3 → Bool → Fin 3 × List Bool
  | 0, false => (0, [true])
  | 0, true => (1, [])
  | 1, b => (2, [false, b])
  | 2, b => (2, [b])

private theorem scan_decStep (l : List Bool) :
    scan decStep (fun _ => []) 0 l = decBits l := by
  have h₂ (l : List Bool) : scan decStep (fun _ => []) 2 l = l := by
    induction l with
    | nil => rfl
    | cons b l ih => simp [scan, decStep, ih]
  have h₁ (l : List Bool) :
      scan decStep (fun _ => []) 1 l = if l = [] then [] else false :: l := by
    cases l with
    | nil => rfl
    | cons b l => simp [scan, decStep, h₂]
  induction l with
  | nil => rfl
  | cons b l ih => cases b <;> simp [scan, decStep, decBits, ih, h₁]

private theorem polyDecBits : IsPolyTime decBits := by
  have h := polyScan decStep (fun _ => []) 0
  rwa [show scan decStep (fun _ => []) 0 = decBits from funext scan_decStep] at h

private theorem length_decBits_le (l : List Bool) : (decBits l).length ≤ l.length := by
  induction l with
  | nil => simp [decBits]
  | cons b l ih =>
    cases b
    · simp [decBits]; omega
    · by_cases h : l = [] <;> simp [decBits, h]

private theorem encodeNat_isEmpty (n : ℕ) : (encodeNat n).isEmpty = decide (n = 0) := by
  by_cases h : n = 0
  · subst h; rfl
  · have hne : encodeNat n ≠ [] := by
      intro he
      have := decode_encodeNat n
      rw [he] at this
      exact h this.symm
    simp [h, hne]

private theorem frames_cons_isEmpty (b : List Bool) (bs : List (List Bool)) :
    (delimit b ++ (bs.map delimit).flatten).isEmpty = false := by
  cases b <;> simp [delimit]

-- One step on `delimit d ++ xs`: while `d` encodes a positive number and `xs` has a frame, count
-- `d` down by one and skip the first frame of `xs`.
private def countStep (s : List Bool) : List Bool :=
  let d := firstFrame s
  let xs := afterFrame s
  delimit (if xs.isEmpty then d else decBits d) ++ (if d.isEmpty then xs else afterFrame xs)

private theorem countStep_iterate : ∀ (k n : ℕ) (bs : List (List Bool)), bs.length ≤ k →
    countStep^[k] (delimit (encodeNat n) ++ (bs.map delimit).flatten) =
      delimit (encodeNat (n - bs.length)) ++ ((bs.drop n).map delimit).flatten := by
  intro k
  induction k with
  | zero =>
    intro n bs h
    rw [List.eq_nil_of_length_eq_zero (by omega : bs.length = 0)]
    simp
  | succ k ih =>
    intro n bs h
    cases bs with
    | nil =>
      have hfix : countStep (delimit (encodeNat n) ++ []) = delimit (encodeNat n) ++ [] := by
        simp only [countStep, firstFrame_delimit, afterFrame_delimit, List.isEmpty_nil, ite_true,
          afterFrame_nil]
        split <;> rfl
      simp only [List.map_nil, List.flatten_nil, List.length_nil, Nat.sub_zero, List.drop_nil]
      exact Function.iterate_fixed hfix _
    | cons b bs =>
      cases n with
      | zero =>
        have hfix : countStep (delimit (encodeNat 0) ++ ((b :: bs).map delimit).flatten) =
            delimit (encodeNat 0) ++ ((b :: bs).map delimit).flatten := by
          simp only [countStep, firstFrame_delimit, afterFrame_delimit, List.map_cons,
            List.flatten_cons, frames_cons_isEmpty, encodeNat_isEmpty, decide_true, ite_true,
            Bool.false_eq_true, ite_false]
          rfl
        rw [Function.iterate_fixed hfix]
        simp
      | succ m =>
        rw [Function.iterate_succ_apply]
        have hs : countStep (delimit (encodeNat (m + 1)) ++ ((b :: bs).map delimit).flatten) =
            delimit (encodeNat m) ++ (bs.map delimit).flatten := by
          simp only [countStep, firstFrame_delimit, afterFrame_delimit, List.map_cons,
            List.flatten_cons, frames_cons_isEmpty, encodeNat_isEmpty, Bool.false_eq_true,
            ite_false, decBits_encodeNat, Nat.add_one_ne_zero, decide_false]
        rw [hs, ih m bs (by simp at h; omega)]
        simp

private theorem length_countStep (s : List Bool) : (countStep s).length ≤ s.length + 1 := by
  have h₁ := length_frames s
  have h₂ := length_decBits_le (firstFrame s)
  have h₃ := length_afterFrame_le (afterFrame s)
  simp only [countStep, List.length_append, length_delimit]
  split <;> split <;> omega

private theorem polyCountStep : IsPolyTime countStep := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  exact polyPack (polyIte (hA.comp polyIsEmpty) hF (hF.comp polyDecBits))
    (polyIte (hF.comp polyIsEmpty) hA (hA.comp hA))

-- The countdown on `delimit j ++ xs`: the number that `j` encodes minus the number of frames of
-- `xs`, in canonical binary, as the first frame.
private def countdown (s : List Bool) : List Bool :=
  let t := delimit (Cslib.Complexity.FramedCNF.normalizeNat (firstFrame s)) ++ afterFrame s
  countStep^[(bitEncode t).length + 1] t

private theorem polyCountdown : IsPolyTime countdown := by
  have hinit := polyPack (polyFirstFrame.comp
    Cslib.Complexity.FramedCNF.NormalizeMachine.isPolyTime_normalizeNat) polyAfterFrame
  have hiter := IsPolyTime.iterate polyCountStep 3 (fun t => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := length_countStep t
    omega)
  exact hinit.comp hiter

private theorem countdown_frames (j : List Bool) (bs : List (List Bool)) :
    countdown (delimit j ++ (bs.map delimit).flatten) =
      delimit (encodeNat (decodeNat j - bs.length)) ++
        ((bs.drop (decodeNat j)).map delimit).flatten := by
  simp only [countdown, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  apply countStep_iterate
  have := Cslib.Complexity.PolynomialEncoding.blocks_length_le
    (fuel := ((bs.map delimit).flatten).length)
    (undelimitBlocks_flatten_delimit bs)
  rw [length_bitEncode_bits]
  simp only [List.length_append, length_delimit]
  omega

/-! ### The raw check -/

-- The check on a raw instance `x` and a raw certificate `w`.
private def checkRaw (x w : List Bool) : Bool :=
  all2 ltRaw [] (firstFrame w) (afterFrame (firstFrame w ++ delimit (firstFrame x))) &&
    all2 witnessRaw (delimit (firstFrame (afterFrame x)) ++ firstFrame w) (firstFrame w)
      (afterFrame w) &&
    allF coverRaw (firstFrame w) (firstFrame (afterFrame x)) &&
    !decide (decodeNat (afterFrame (afterFrame x)) <
      decodeNat (firstFrame (countdown (delimit (firstFrame x) ++ firstFrame w))))

/-! ### The raw check reads the decoded check -/

-- A raw list of naturals is the list of its frames, which decode one by one.
private theorem nats_of_decode {y : List Bool} {D : List ℕ}
    (h : bitDecode (α := List ℕ) y = some D) :
    ∃ bs : List (List Bool), y = (bs.map delimit).flatten ∧ D = bs.map decodeNat := by
  change (undelimitBlocks y).bind (List.mapM bitDecode) = some D at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  refine ⟨bs, Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb, ?_⟩
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hb hm
  induction hf with
  | nil => rfl
  | cons hba _ ih =>
    rw [List.map_cons, ih]
    exact congrArg (· :: _) (Option.some.inj hba).symm

private theorem natPair_of_decode {q : List Bool} {a b : ℕ} (h : bitDecode q = some (a, b)) :
    decodeNat (firstFrame q) = a ∧ decodeNat (afterFrame q) = b :=
  ⟨Option.some.inj (decode_pair_fields h).1, Option.some.inj (decode_pair_fields h).2⟩

private theorem sortedRaw_eq {Dw nw : List Bool} {D : List ℕ}
    (hD : bitDecode (α := List ℕ) Dw = some D) :
    all2 ltRaw [] Dw (afterFrame (Dw ++ delimit nw)) =
      (D.zip (D ++ [decodeNat nw]).tail).all fun p => decide (p.1 < p.2) := by
  obtain ⟨bs, rfl, rfl⟩ := nats_of_decode hD
  have hs : afterFrame ((bs.map delimit).flatten ++ delimit nw) =
      (((bs ++ [nw]).tail).map delimit).flatten := by
    cases bs with
    | nil => simpa using afterFrame_delimit nw []
    | cons b bs => simp [List.append_assoc]
  have hm : bs.map decodeNat ++ [decodeNat nw] = (bs ++ [nw]).map decodeNat := by simp
  rw [hs, all2_frames, hm, ← List.map_tail, List.zip_map, List.all_map]
  have hl : bs.length = (bs ++ [nw]).tail.length := by simp
  simp only [hl, decide_true, Bool.true_and]
  rfl

private theorem eqRaw_any {Dw : List Bool} {D : List ℕ} (hD : bitDecode (α := List ℕ) Dw = some D)
    (v : List Bool) : anyF eqRaw v Dw = inList D (decodeNat v) :=
  anyF_decode hD fun d a hd => by simp only [eqRaw, Option.some.inj hd]

private theorem witnessRaw_eq {Ew Dw dw uw : List Bool} {E : List (ℕ × ℕ)} {D : List ℕ}
    {d u : ℕ} (hE : bitDecode Ew = some E) (hD : bitDecode (α := List ℕ) Dw = some D)
    (hd : bitDecode (α := ℕ) dw = some d) (hu : bitDecode (α := ℕ) uw = some u) :
    witnessRaw (delimit Ew ++ Dw) dw uw = (joins E d u && !inList D u) := by
  have hj : anyF joinsRaw (delimit dw ++ uw) Ew = joins E d u := by
    unfold joins
    refine anyF_decode hE fun ew e he => ?_
    obtain ⟨a, b⟩ := e
    obtain ⟨h₁, h₂⟩ := natPair_of_decode he
    simp only [joinsRaw, firstFrame_delimit, afterFrame_delimit, h₁, h₂, Option.some.inj hd,
      Option.some.inj hu]
  simp only [witnessRaw, firstFrame_delimit, afterFrame_delimit, hj, eqRaw_any hD,
    Option.some.inj hu]

private theorem coverRaw_eq {Dw ew : List Bool} {D : List ℕ} {e : ℕ × ℕ}
    (hD : bitDecode (α := List ℕ) Dw = some D) (he : bitDecode ew = some e) :
    coverRaw Dw ew = (inList D e.1 || inList D e.2) := by
  obtain ⟨a, b⟩ := e
  obtain ⟨h₁, h₂⟩ := natPair_of_decode he
  simp only [coverRaw, eqRaw_any hD, h₁, h₂]

private theorem sizeRaw_eq {nw Kw Dw : List Bool} {D : List ℕ}
    (hD : bitDecode (α := List ℕ) Dw = some D) :
    (!decide (decodeNat Kw < decodeNat (firstFrame (countdown (delimit nw ++ Dw))))) =
      decide (decodeNat nw - D.length ≤ decodeNat Kw) := by
  obtain ⟨bs, rfl, rfl⟩ := nats_of_decode hD
  rw [countdown_frames, firstFrame_delimit, decode_encodeNat, List.length_map]
  by_cases h : decodeNat nw - bs.length ≤ decodeNat Kw
  · simp [h]
  · simp [h, Nat.lt_of_not_le h]

-- On a decoded instance and certificate, the raw check is the check.
private theorem checkRaw_eq {x w : List Bool} {i : IndependentDominatingSetInstance}
    {T : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some T) :
    checkRaw x w = check i T := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨D, W⟩ := T
  obtain ⟨hN, hx₁⟩ := decode_pair_fields hx
  obtain ⟨hE, hK⟩ := decode_pair_fields hx₁
  obtain ⟨hD, hW⟩ := decode_pair_fields hw
  simp only [checkRaw, check]
  rw [sortedRaw_eq hD,
    all2_decode hD hW (Q := fun d u => joins E d u && !inList D u)
      fun d u a b hd hu => witnessRaw_eq hE hD hd hu,
    allF_decode hE (Q := fun e => inList D e.1 || inList D e.2) fun e a he => coverRaw_eq hD he,
    sizeRaw_eq hD, Option.some.inj hN, Option.some.inj hK]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hLt : IsPolyTime fun s => ltRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyNatLt (hA.comp hF) (hA.comp hA)
  have hEq : IsPolyTime fun s => eqRaw (firstFrame s) (afterFrame s) := polyNatEq hA hF
  have hJoins : IsPolyTime fun s => joinsRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hF)) (polyNatEq (hA.comp hA) (hF.comp hA)))
      (combine Bool.and (polyNatEq (hA.comp hF) (hF.comp hA)) (polyNatEq (hA.comp hA) (hF.comp hF)))
  have hWit : IsPolyTime fun s => witnessRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine Bool.and (polyAnyF hJoins (polyPack (hA.comp hF) (hA.comp hA)) (hF.comp hF))
      (polyNotB (polyAnyF hEq (hA.comp hA) (hF.comp hA)))
  have hCov : IsPolyTime fun s => coverRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyAnyF hEq (hA.comp hF) hF) (polyAnyF hEq (hA.comp hA) hF)
  have hD := hW.comp hF
  have hN := hX.comp hF
  have hE := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hSorted := polyAll2 hLt (polyConst []) hD ((polyAppend hD (hN.comp polyDelimit)).comp hA)
  have hWitAll := polyAll2 hWit (polyPack hE hD) hD (hW.comp hA)
  have hCovAll := polyAllF hCov hD hE
  have hSize := polyNotB (polyNatLt hK (((polyPack hN hD).comp polyCountdown).comp hF))
  exact combine Bool.and (combine Bool.and (combine Bool.and hSorted hWitAll) hCovAll) hSize

-- The verifier on an encoded instance `x` and a certificate `w = delimit w₁ ++ w₂`: `x` decodes,
-- `w₂` decodes as a certificate, `w₁` passes the GRAPH COLORING check of `(n, E, n)`, and `w₂`
-- passes the raw check.
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := IndependentDominatingSetInstance) q.1).isSome &&
    (bitDecode (α := Certificate) (afterFrame q.2)).isSome &&
    GraphColoring.Verification.gcCheck (reduce q.1) (firstFrame q.2) &&
    checkRaw q.1 (afterFrame q.2)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable IndependentDominatingSetInstance :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list polyDecodable_nat)
  have hgc := (Cslib.Complexity.PolynomialEncoding.StreamScan.polyPair
    (hX.comp polyReduce) (hW.comp polyFirstFrame)).comp
      GraphColoring.Verification.isPolyTime_gcCheck
  have h := combine Bool.and (combine Bool.and
    (combine Bool.and (hinst _ hX) (hcert _ (hW.comp polyAfterFrame))) hgc)
    (polyCheckRaw hX (hW.comp polyAfterFrame))
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### The certificate is short -/

private theorem size_le_of_decode {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := IndependentDominatingSetInstance) x = some (n, E, K)) :
    n.size ≤ x.length + 1 := by
  have h₁ := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame x)
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
    MetaMathlibExt.BinaryNatEncoding.length_encodeNat,
    Option.some.inj (decode_pair_fields hx).1] at h₁
  have h₂ := length_frames x
  omega

private theorem length_certificate_le {x : List Bool} {n K : ℕ} {E : List (ℕ × ℕ)}
    (hx : bitDecode (α := IndependentDominatingSetInstance) x = some (n, E, K)) {T : Certificate}
    (hD : T.1.length ≤ 2 * E.length) (hW : T.2.length = T.1.length)
    (hD' : ∀ v ∈ T.1, v < n) (hW' : ∀ v ∈ T.2, v < n) :
    (bitEncode T).length ≤ 6 * x.length * (2 * x.length + 3) + 1 := by
  obtain ⟨D, W⟩ := T
  have hE : E.length ≤ x.length :=
    Cslib.Complexity.PolynomialEncoding.decoded_middle_list_length_le hx
  have hn := size_le_of_decode hx
  have hDl := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le D (x.length + 1)
    fun v hv => (Nat.size_le_size (hD' v hv).le).trans hn
  have hWl := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le W (x.length + 1)
    fun v hv => (Nat.size_le_size (hW' v hv).le).trans hn
  change (delimit (bitEncode D) ++ bitEncode W).length ≤ _
  simp only [List.length_append, length_delimit]
  dsimp only at hD hW
  have h₁ : D.length * (2 * (x.length + 1) + 1) ≤ 2 * x.length * (2 * x.length + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₂ : W.length * (2 * (x.length + 1) + 1) ≤ 2 * x.length * (2 * x.length + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have h₃ : 6 * x.length * (2 * x.length + 3) = 3 * (2 * x.length * (2 * x.length + 3)) := by
    ring
  omega

/-- **INDEPENDENT DOMINATING SET belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem independentDominatingSet_mem_NP :
    independentDominatingSetDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 300 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := IndependentDominatingSetInstance) x with
  | none => simp [independentDominatingSetDec, hx, verify]
  | some i =>
    obtain ⟨n, E, K⟩ := i
    simp only [independentDominatingSetDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨w₁, hw₁, hg⟩ :=
        (GraphColoring.Verification.graphColoringDec_iff (reduce x)).1 (gc_complete hx hw)
      obtain ⟨T, hT, hD, hW, hD', hW'⟩ := check_complete hw hf
      refine ⟨delimit w₁ ++ bitEncode T, ?_, ?_⟩
      · have hc := length_certificate_le hx hD hW hD' hW'
        have hr := length_reduce_le x
        rw [GraphColoring.Verification.eval_witnessBound] at hw₁
        have hw₁' : w₁.length ≤ 15 * (2 * x.length + 3) ^ 2 :=
          hw₁.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2))
        simp only [List.length_append, length_delimit, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        nlinarith
      · simp only [verify, hx, Option.isSome_some, afterFrame_delimit, firstFrame_delimit,
          bitDecode_bitEncode, hg, checkRaw_eq hx (bitDecode_bitEncode T), hT, Bool.and_self]
    · rintro ⟨w, -, hv⟩
      simp only [verify, Bool.and_eq_true] at hv
      obtain ⟨⟨⟨-, hT⟩, hg⟩, hc⟩ := hv
      obtain ⟨T, hT⟩ := Option.isSome_iff_exists.mp hT
      have hw := gc_sound hx hg
      exact ⟨hw, check_sound hw (by rwa [checkRaw_eq hx hT] at hc)⟩

end MetaMathlibExt.Complexity.NPComplete.IndependentDominatingSet
