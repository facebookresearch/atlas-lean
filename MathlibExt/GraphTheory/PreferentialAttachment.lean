/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph
public import MathlibExt.Probability.ProbabilityMassFunction.Expectation
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Barabási–Albert preferential attachment model (LCD formulation)

The Bollobás–Riordan–Spencer–Tusnády linearized chord diagram (LCD) formulation of the
Barabási–Albert preferential attachment model: a growing random multigraph sequence
`G_m⁽ᵗ⁾` indexed by `t ≥ 1`, with integer parameter `m ≥ 1`. The graph starts from a single
vertex with `m` loops; each arriving vertex attaches `m` edges sequentially to existing
vertices or itself, each attachment with probability proportional to the current degree
(loops counting twice, the arriving vertex counting the fixed end of its new edge).

Definition item 1 (`m = 1` base process): with `m = 1`, `P 0` is one vertex with a single
self-loop, and with `t = s - 2` the single factor of `paWeight` has denominator `2 * s - 1`,
numerator `d(vᵢ)` for an old target `vᵢ` and `0 + 1` for the arriving vertex `Fin.last _`
(whose intermediate degree is `0` before its edge is added).

Sources: A.-L. Barabási and R. Albert, "Emergence of scaling in random networks", _Science_
286 (1999), no. 5439, 509–512; B. Bollobás, O. Riordan, J. Spencer, and G. Tusnády, "The
degree sequence of a scale-free random graph process", _Random Structures & Algorithms_ 18
(2001), no. 3, 279–290, Section 2; R. van der Hofstad, _Random Graphs and Complex Networks,
Volume 1_, Cambridge University Press, 2017, Chapter 8, Section 8.2.
-/

set_option autoImplicit false

@[expose] public section

open scoped BigOperators

namespace MathlibExt.GraphTheory.BarabasiAlbertWanted

/-- Snapshot of the preferential attachment multigraph with `t` vertices and `m * t` edges:
the two endpoint maps of every edge. New edges are oriented out of their birth vertex;
loops and parallel edges are allowed. -/
abbrev PASnapshot (m t : ℕ) := (Fin (m * t) → Fin t) × (Fin (m * t) → Fin t)

/-- Initial-segment embedding of the old edges into the edge set after one growth step. -/
def paEdgeEmbed {m t : ℕ} (e : Fin (m * (t + 1))) : Fin (m * (t + 2)) :=
  ⟨e.val, by
    have h : m * (t + 2) = m * (t + 1) + m := by
      rw [show t + 2 = (t + 1) + 1 from rfl, Nat.mul_add, Nat.mul_one]
    omega⟩

/-- Initial-segment embedding of the old vertices into the vertex set after one growth
step. -/
def paVertEmbed {t : ℕ} (v : Fin (t + 1)) : Fin (t + 2) :=
  ⟨v.val, by omega⟩

/-- The `k`-th new edge (zero-indexed) added by the arriving vertex. -/
def paNewEdge {m t : ℕ} (k : Fin m) : Fin (m * (t + 2)) :=
  ⟨m * (t + 1) + k.val, by
    have h : m * (t + 2) = m * (t + 1) + m := by
      rw [show t + 2 = (t + 1) + 1 from rfl, Nat.mul_add, Nat.mul_one]
    omega⟩

/-- `s'` extends `s` when every old edge keeps its endpoints. -/
def IsExtension {m t : ℕ} (s : PASnapshot m (t + 1)) (s' : PASnapshot m (t + 2)) : Prop :=
  ∀ e : Fin (m * (t + 1)),
    s'.1 (paEdgeEmbed e) = paVertEmbed (s.1 e) ∧
    s'.2 (paEdgeEmbed e) = paVertEmbed (s.2 e)

/-- The new edges are oriented out of the arriving vertex `Fin.last _`. -/
def NewEdgesOriented {m t : ℕ} (s' : PASnapshot m (t + 2)) : Prop :=
  ∀ k : Fin m, s'.1 (paNewEdge (m := m) (t := t) k) = Fin.last (t + 1)

/-- Degree of `v` in the snapshot `s`: endpoint incidences, so a loop contributes two
(`EndpointMapMultigraph.degreeWithin`). -/
noncomputable def paDegree {m t : ℕ} (s : PASnapshot m t) (v : Fin t) : ℕ :=
  EndpointMapMultigraph.degreeWithin s.1 s.2 Finset.univ v

/-- Degree of `v` after the first `j` of the `m` new edges have been attached: the degree in
the restriction of `s'` to the `m * (t + 1) + j` oldest edges. -/
noncomputable def paIntermediateDeg {m t : ℕ} (s' : PASnapshot m (t + 2))
    (j : ℕ) (hj : m * (t + 1) + j ≤ m * (t + 2)) (v : Fin (t + 2)) : ℕ :=
  EndpointMapMultigraph.degreeWithin
    (fun e : Fin (m * (t + 1) + j) => s'.1 (Fin.castLE hj e))
    (fun e : Fin (m * (t + 1) + j) => s'.2 (Fin.castLE hj e))
    Finset.univ v

/-- Product over the `m` sequential attachments of the degree-proportional attachment
probabilities: the `j`-th new edge attaches to its target `w` (read off `s'`) with
probability `(deg(w) + [w is the arriving vertex]) / (2 * E + 1)`, where `deg` is the
target's degree in the intermediate graph with the previous new edges added and `E` is the
number of edges already present. -/
noncomputable def paWeight {m t : ℕ} (s' : PASnapshot m (t + 2)) : ENNReal :=
  ∏ j : Fin m,
    (((paIntermediateDeg (m := m) (t := t) s' j.val
          (by
            have h : m * (t + 2) = m * (t + 1) + m := by
              rw [show t + 2 = (t + 1) + 1 from rfl, Nat.mul_add, Nat.mul_one]
            omega)
          (s'.2 (paNewEdge (m := m) (t := t) j)) +
        (if s'.2 (paNewEdge (m := m) (t := t) j) = Fin.last (t + 1) then 1
          else 0) : ℕ) : ENNReal) /
      (((2 * (m * (t + 1) + j.val) + 1 : ℕ)) : ENNReal))

end MathlibExt.GraphTheory.BarabasiAlbertWanted

end

public section

namespace MathlibExt.GraphTheory.BarabasiAlbertWanted

open Finset

private abbrev oldEdges (m t : ℕ) := m * (t + 1)
private abbrev VNew (t : ℕ) := Fin (t + 2)

private theorem append_at {α : Type*} {b j : ℕ} (old : Fin b → α) (added : Fin j → α)
    (e : Fin (b + j)) : Fin.append old added e =
      if h : e.val < b then old ⟨e.val, h⟩ else added ⟨e.val - b, by omega⟩ := by
  induction e using Fin.addCases <;> simp [Fin.is_lt]

private def partialEnds {m t j : ℕ} (s : PASnapshot m (t + 1)) (a : Fin j → VNew t) :=
  (Fin.append (fun e ↦ paVertEmbed (s.1 e)) (fun _ : Fin j ↦ Fin.last (t + 1)),
   Fin.append (fun e ↦ paVertEmbed (s.2 e)) a)

private noncomputable def weightAt {m t j : ℕ} (s : PASnapshot m (t + 1)) (a : Fin j → VNew t)
    (v : VNew t) : ℕ :=
  let ends := partialEnds s a
  EndpointMapMultigraph.degreeWithin ends.1 ends.2 univ v + if v = Fin.last (t + 1) then 1 else 0

private theorem sum_degrees {V E : Type*} [Fintype V] [Fintype E] (x y : E → V) :
    ∑ v, EndpointMapMultigraph.degreeWithin x y univ v = 2 * Fintype.card E := by
  classical
  have fiber (f : E → V) : ∑ v, (univ.filter (fun e ↦ f e = v)).card = Fintype.card E := by
    have h := sum_card_fiberwise_eq_card_filter (univ : Finset E) (univ : Finset V) f
    convert h using 1; simp
  simp only [EndpointMapMultigraph.degreeWithin, sum_add_distrib, fiber, two_mul]

private theorem weight_total {m t j : ℕ} (s : PASnapshot m (t + 1)) (a : Fin j → VNew t) :
    ∑ v, weightAt s a v = 2 * (oldEdges m t + j) + 1 := by
  simp only [weightAt, sum_add_distrib, sum_degrees, Fintype.card_fin]; simp

/-- **Conditional target law for one preferential-attachment edge.** Given an old labelled
snapshot and the ordered targets already drawn for the arriving vertex, the next target has
probability proportional to its intermediate degree, with one additional unit for the new
vertex. Every previous self-loop contributes two degree incidences.

Source: B. Bollobás, O. Riordan, J. Spencer and G. Tusnády, *The degree sequence of a scale-free
random graph process*, [§2, Eq. (1) and the following paragraph, p. 3](https://cs.nyu.edu/~spencer/papers/belariordanpapersubm.pdf#page=10),
for the sequential rule with $m\ge1$ and $j<m$. The same kernel is defined here for arbitrary
old endpoint arrays and prefix lengths. -/
noncomputable def paNextTarget {m t j : ℕ} (s : PASnapshot m (t + 1)) (a : Fin j → Fin (t + 2)) :
    PMF (Fin (t + 2)) := by
  let W := 2 * (oldEdges m t + j) + 1
  exact PMF.ofFintype (fun v ↦ (weightAt s a v : ENNReal) / W) (by
    rw [← ENNReal.sum_div, ← Nat.cast_sum, weight_total]
    exact ENNReal.div_self (by simp) (ENNReal.natCast_ne_top _))

-- The finite chain rule: summing out the last target leaves exactly the mass of the prefix.
private def takeFirst {α : Type*} {q : ℕ} (a : Fin q → α) (j : Fin q) : Fin j.val → α :=
  fun i ↦ a ⟨i.val, i.isLt.trans j.isLt⟩

private noncomputable def historyMass {α : Type*} (K : (j : ℕ) → (Fin j → α) → PMF α)
    {q : ℕ} (a : Fin q → α) : ENNReal := ∏ j, K j.val (takeFirst a j) (a j)

private theorem history_snoc {α : Type*} (K : (j : ℕ) → (Fin j → α) → PMF α)
    {q : ℕ} (a : Fin (q + 1) → α) : historyMass K a =
      historyMass K (Fin.init a) * K q (Fin.init a) (a (Fin.last q)) := by
  rw [historyMass, Fin.prod_univ_castSucc]; rfl

private noncomputable def historyLaw {α : Type*} [Fintype α] (K : (j : ℕ) → (Fin j → α) → PMF α)
    (q : ℕ) : PMF (Fin q → α) := by
  apply PMF.ofFintype (historyMass K)
  induction q with
  | zero => simp [historyMass]
  | succ q ih =>
    let D := (Fin.snocEquiv (fun _ : Fin (q + 1) ↦ α)).symm
    calc
      _ = ∑ z : α × (Fin q → α), historyMass K z.2 * K q z.2 z.1 :=
        Fintype.sum_equiv D _ _ (fun a ↦ history_snoc K a)
      _ = 1 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]; simp_rw [← Finset.mul_sum]
        simp only [← tsum_fintype (L := SummationFilter.unconditional _), PMF.tsum_coe, mul_one]
        simpa only [tsum_fintype] using ih

private theorem length_eq (m t : ℕ) : oldEdges m t + m = m * (t + 2) := by
  exact (Nat.mul_succ m (t + 1)).symm

private def extendSnapshot {m t : ℕ} (s : PASnapshot m (t + 1)) (a : Fin m → VNew t) :
    PASnapshot m (t + 2) :=
  let f := partialEnds s a
  (fun e ↦ f.1 (Fin.cast (length_eq m t).symm e), fun e ↦ f.2 (Fin.cast (length_eq m t).symm e))

private theorem old_ends {m t : ℕ} (s : PASnapshot m (t + 1)) (a : Fin m → VNew t) :
    IsExtension s (extendSnapshot s a) := by
  intro e; simp [extendSnapshot, partialEnds, append_at, paEdgeEmbed, e.isLt]

private theorem new_ends {m t : ℕ} (s : PASnapshot m (t + 1)) (a : Fin m → VNew t) (r : Fin m) :
    (extendSnapshot s a).1 (paNewEdge r) = Fin.last (t + 1) ∧
      (extendSnapshot s a).2 (paNewEdge r) = a r := by
  simp [extendSnapshot, partialEnds, append_at, paNewEdge]

private theorem split_edge {m t : ℕ} (e : Fin (m * (t + 2))) :
    (∃ i, e = paEdgeEmbed (m := m) (t := t) i) ∨ ∃ r, e = paNewEdge (m := m) (t := t) r := by
  by_cases h : e.val < oldEdges m t
  · exact .inl ⟨⟨e.val, h⟩, rfl⟩
  · have eq := length_eq m t
    refine .inr ⟨⟨e.val - oldEdges m t, by omega⟩, Fin.ext ?_⟩
    change e.val = oldEdges m t + (e.val - oldEdges m t); omega

private theorem recover {m t : ℕ} {s : PASnapshot m (t + 1)} {u : PASnapshot m (t + 2)}
    (old : IsExtension s u) (oriented : NewEdgesOriented (m := m) (t := t) u) :
    extendSnapshot s (fun r ↦ u.2 (paNewEdge r)) = u := by
  apply Prod.ext <;> funext e <;> rcases split_edge e with ⟨i, rfl⟩ | ⟨r, rfl⟩
  · exact (old_ends s (fun r ↦ u.2 (paNewEdge r)) i).1.trans (old i).1.symm
  · exact (new_ends s (fun j ↦ u.2 (paNewEdge j)) r).1.trans (oriented r).symm
  · exact (old_ends s (fun r ↦ u.2 (paNewEdge r)) i).2.trans (old i).2.symm
  · exact (new_ends s (fun j ↦ u.2 (paNewEdge j)) r).2

private theorem inject {m t : ℕ} : Function.Injective
    (fun z : PASnapshot m (t + 1) × (Fin m → VNew t) ↦ extendSnapshot z.1 z.2) := by
  rintro ⟨s, a⟩ ⟨u, b⟩ eq
  change extendSnapshot s a = extendSnapshot u b at eq
  have old := old_ends s a; rw [eq] at old
  have old' := old_ends u b
  apply Prod.ext
  · apply Prod.ext <;> funext i <;> apply Fin.ext
    · exact congrArg (Fin.val (n := t + 2)) ((old i).1.symm.trans (old' i).1)
    · exact congrArg (Fin.val (n := t + 2)) ((old i).2.symm.trans (old' i).2)
  · funext r; have one := (new_ends s a r).2; rw [eq] at one
    exact one.symm.trans (new_ends u b r).2

private theorem restrict_ends {m t : ℕ} (s : PASnapshot m (t + 1)) (a : Fin m → VNew t)
    (j : Fin m) (b : oldEdges m t + j.val ≤ m * (t + 2)) :
    let u := extendSnapshot s a
    (fun e : Fin (oldEdges m t + j.val) ↦ u.1 (Fin.castLE b e)) =
        (partialEnds s (takeFirst a j)).1 ∧
    (fun e : Fin (oldEdges m t + j.val) ↦ u.2 (Fin.castLE b e)) =
        (partialEnds s (takeFirst a j)).2 := by
  intro u; constructor <;> funext e <;> by_cases old : e.val < oldEdges m t <;>
    simp [u, extendSnapshot, partialEnds, append_at, takeFirst, old, oldEdges] at *

private theorem weight_eq {m t : ℕ} (s : PASnapshot m (t + 1)) (a : Fin m → VNew t) :
    historyMass (fun _ b ↦ paNextTarget s b) a = paWeight (extendSnapshot s a) := by
  unfold historyMass paWeight; apply prod_congr rfl; intro j _
  have b : oldEdges m t + j.val ≤ m * (t + 2) := by have := length_eq m t; omega
  have key : paIntermediateDeg (extendSnapshot s a) j.val b =
      EndpointMapMultigraph.degreeWithin (partialEnds s (takeFirst a j)).1
        (partialEnds s (takeFirst a j)).2 univ := by
    unfold paIntermediateDeg; rw [(restrict_ends s a j b).1, (restrict_ends s a j b).2]
  rw [key, (new_ends s a j).2]; rfl

private noncomputable def joint {A B : Type*} [Fintype A] [Fintype B] (P : PMF A) (K : A → PMF B) :
    PMF (A × B) := PMF.ofFintype (fun z ↦ P z.1 * K z.1 z.2) (by
    rw [Fintype.sum_prod_type]; simp_rw [← mul_sum]
    have all (Q : PMF B) : ∑ b, Q b = 1 := by simpa only [tsum_fintype] using Q.tsum_coe
    simp only [all, mul_one]; simpa only [tsum_fintype] using P.tsum_coe)

private noncomputable def advance {m t : ℕ} (P : PMF (PASnapshot m (t + 1))) :
    PMF (PASnapshot m (t + 2)) :=
  (joint P (fun s ↦ historyLaw (fun _ b ↦ paNextTarget s b) m)).map
    (fun z ↦ extendSnapshot z.1 z.2)

private theorem advance_ok {m t : ℕ} (P : PMF (PASnapshot m (t + 1))) (s : PASnapshot m (t + 1))
    (a : Fin m → VNew t) :
    advance P (extendSnapshot s a) = P s * paWeight (extendSnapshot s a) := by
  classical
  rw [advance, PMF.map_apply, tsum_eq_single (s, a)]
  · simp only [ite_true, joint, historyLaw, PMF.ofFintype_apply, weight_eq]
  · intro z ne; rw [ite_eq_right (fun eq ↦ ne (inject eq.symm))]

private theorem advance_bad {m t : ℕ} (P : PMF (PASnapshot m (t + 1))) (u : PASnapshot m (t + 2))
    (bad : (¬ ∃ s, IsExtension (m := m) (t := t) s u) ∨ ¬ NewEdgesOriented (m := m) (t := t) u) :
    advance P u = 0 := by
  classical
  rw [advance, PMF.map_apply, tsum_fintype]; apply Finset.sum_eq_zero
  rintro ⟨s, a⟩ _; apply ite_eq_right; intro eq; subst u
  rcases bad with old | dir
  · exact old ⟨s, old_ends s a⟩
  · exact dir (fun r ↦ (new_ends s a r).1)

private noncomputable def law (m : ℕ) : (t : ℕ) → PMF (PASnapshot m (t + 1))
  | 0 => PMF.pure (fun _ ↦ 0, fun _ ↦ 0)
  | t + 1 => advance (law m t)

/-- The Barabási–Albert preferential attachment model with out-degree `m ≥ 1`, in the
Bollobás–Riordan–Spencer–Tusnády linearized chord diagram (LCD) formulation: the sequence of
laws `P t` of the growing random multigraph `G_m⁽ᵗ⁺¹⁾` with `t + 1` vertices and
`m * (t + 1)` edges.

Conventions (derived here): vertices are `Fin (t + 1)` and edges `Fin (m * (t + 1))`; the
arriving vertex is `Fin.last _`; each new edge is oriented out of the arriving vertex toward
its attachment target; degrees count endpoint incidences, so a loop contributes two
(`EndpointMapMultigraph.degreeWithin`).

The laws satisfy: `P 0` is the single vertex with `m` loops; and for each step, if `s'`
extends `s` with new edges oriented out of the arriving vertex, then `P (t + 1) s'` is
`P t s` times the product over the `m` sequential attachments of
`(deg + self) / (2 * E + 1)`, where `deg` is the target's degree in the intermediate graph,
`self` is `1` when the target is the arriving vertex itself and `0` otherwise, and `E` is
the number of edges already present; snapshots that extend no predecessor, or whose new
edges are misoriented, have probability `0`.

Definition item 1 (`m = 1` base process): with `m = 1`, `P 0` is one vertex with a single
self-loop, and with `t = s - 2` the single factor of `paWeight` has denominator `2 * s - 1`,
numerator `d(vᵢ)` for an old target `vᵢ` and `0 + 1` for the arriving vertex `Fin.last _`
(whose intermediate degree is `0` before its edge is added).

Sources:
- B. Bollobás, O. Riordan, J. Spencer and G. Tusnády, *The degree sequence of a scale-free
  random graph process*, [§2, Eq. (1) and the following paragraph, p. 3](https://cs.nyu.edu/~spencer/papers/belariordanpapersubm.pdf#page=10),
  for the sequential degree-proportional rule, the outward half-edge and the starting vertex
  with loops.
- R. van der Hofstad, *Random Graphs and Complex Networks, Volume 1*, Cambridge University
  Press, 2017, [§8.2, Eq. (8.2.1)](https://doi.org/10.1017/9781316779422), the case $\delta=0$.
- A.-L. Barabási and R. Albert, [*Emergence of scaling in random networks*](https://doi.org/10.1126/science.286.5439.509),
  *Science* 286 (1999), 509–512, for the informal preferential-attachment model; the precise
  formulation above is not stated there. -/
noncomputable def barabasiAlbert (m : ℕ) (hm : 1 ≤ m) :
    { P : (t : ℕ) → PMF (PASnapshot m (t + 1)) //
      P 0 = PMF.pure (fun _ => 0, fun _ => 0) ∧
      (∀ t : ℕ, ∀ s : PASnapshot m (t + 1), ∀ s' : PASnapshot m (t + 2),
        IsExtension (m := m) (t := t) s s' →
        NewEdgesOriented (m := m) (t := t) s' →
        P (t + 1) s' = P t s * paWeight (m := m) (t := t) s') ∧
      ∀ t : ℕ, ∀ s' : PASnapshot m (t + 2),
        (¬∃ s : PASnapshot m (t + 1), IsExtension (m := m) (t := t) s s') ∨
          ¬NewEdgesOriented (m := m) (t := t) s' →
        P (t + 1) s' = 0 } := by
  cases m with
  | zero => omega
  | succ k =>
    refine ⟨law (k + 1), rfl, ?_, fun t u bad ↦ advance_bad (law (k + 1) t) u bad⟩
    intro t s u old oriented
    have eq := recover old oriented
    exact eq ▸ advance_ok (law (k + 1) t) s (fun r ↦ u.2 (paNewEdge r))

private abbrev hits {α : Type*} [DecidableEq α] {j : ℕ} (a : Fin j → α) (v : α) :=
  (univ.filter (fun i ↦ a i = v)).card

private theorem hit_append {α : Type*} [DecidableEq α] {b j : ℕ} (x : Fin b → α)
    (a : Fin j → α) (v : α) : hits (Fin.append x a) v = hits x v + hits a v := by
  simp only [hits, card_filter]; rw [Fin.sum_univ_add]
  congr 1
  · apply sum_congr rfl; intro i _; simp
  · apply sum_congr rfl; intro i _; simp

private theorem degree_hits {V E : Type*} [Fintype E] [DecidableEq V] (x y : E → V) (v : V) :
    EndpointMapMultigraph.degreeWithin x y univ v =
      (univ.filter (fun i ↦ x i = v)).card + (univ.filter (fun i ↦ y i = v)).card := by
  classical
  unfold EndpointMapMultigraph.degreeWithin; congr 1 <;> congr 1 <;> ext <;> simp

private theorem embed_inj {t : ℕ} : Function.Injective (@paVertEmbed t) :=
  fun _ _ eq ↦ Fin.ext (congrArg (Fin.val (n := t + 2)) eq)

private theorem not_last {t : ℕ} (i : Fin (t + 1)) : paVertEmbed i ≠ Fin.last (t + 1) := by
  intro eq; have := congrArg Fin.val eq; change i.val = t + 1 at this; omega

private theorem old_weight {m t j : ℕ} (s : PASnapshot m (t + 1)) (a : Fin j → VNew t)
    (i : Fin (t + 1)) : weightAt s a (paVertEmbed i) = paDegree s i + hits a (paVertEmbed i) := by
  have filt (x : Fin (oldEdges m t) → Fin (t + 1)) :
      hits (fun e ↦ paVertEmbed (x e)) (paVertEmbed i) = hits x i := by
    simp only [hits, embed_inj.eq_iff]
  simp only [weightAt, partialEnds, paDegree, degree_hits, hit_append, filt, not_last, ite_false]
  simp [hits, Ne.symm (not_last i), Nat.add_assoc]

private theorem new_weight {m t j : ℕ} (s : PASnapshot m (t + 1)) (a : Fin j → VNew t) :
    weightAt s a (Fin.last (t + 1)) = j + hits a (Fin.last (t + 1)) + 1 := by
  simp only [weightAt, partialEnds, degree_hits, hit_append, ite_true]
  simp [hits, not_last]

private theorem target_val {m t j : ℕ} (s : PASnapshot m (t + 1)) (a : Fin j → VNew t) (v) :
    paNextTarget s a v =
      (weightAt s a v : ENNReal) / ((2 * (oldEdges m t + j) + 1 : ℕ) : ENNReal) := rfl

/-- **Reinforcement within a birth block.** In the LCD process let $E$ be the old edge count.
After $j$ choices, an old vertex of degree $d$ chosen $h$ times has next-target probability
$(d+h)/(2(E+j)+1)$. For the arriving vertex the numerator is $j+h+1$: all $j$ source ends,
the $h$ target ends of loops, and the current outward end count.

Source: B. Bollobás, O. Riordan, J. Spencer and G. Tusnády, *The degree sequence of a scale-free
random graph process*, [§2, Eq. (1) and the following paragraph, p. 3](https://cs.nyu.edu/~spencer/papers/belariordanpapersubm.pdf#page=10),
for sequential attachment and which edge ends are counted. The prefix formulas for arbitrary
endpoint arrays are derived here. -/
theorem paNextTarget_weights {m t j : ℕ} (s : PASnapshot m (t + 1)) (a : Fin j → Fin (t + 2)) :
    let h := fun v ↦ (univ.filter (fun e ↦ a e = v)).card
    let W : ENNReal := ((2 * (m * (t + 1) + j) + 1 : ℕ) : ENNReal)
    (∀ v, paNextTarget s a (paVertEmbed v) =
      ((paDegree s v + h (paVertEmbed v) : ℕ) : ENNReal) / W) ∧
      paNextTarget s a (Fin.last (t + 1)) = ((j + h (Fin.last (t + 1)) + 1 : ℕ) : ENNReal) / W := by
  exact ⟨fun v ↦ by rw [target_val, old_weight], by rw [target_val, new_weight]⟩

/-- **Ordered target history in a preferential-attachment block.** Given the previous
snapshot, the probability law of the first $j$ new targets is the chain of successive
conditional draws: each sequence has the product of its prefix-dependent probabilities.
At $j=m$ this is a full birth block, not $m$ independent draws from the original degrees.
For $j>m$ the law continues drawing from that same vertex rather than starting another block.

Source: B. Bollobás, O. Riordan, J. Spencer and G. Tusnády, *The degree sequence of a scale-free
random graph process*, [§2, p. 3, paragraph after Eq. (1)](https://cs.nyu.edu/~spencer/papers/belariordanpapersubm.pdf#page=10),
for drawing one endpoint at a time. The finite array construction also covers empty histories. -/
noncomputable def paTargetHistory {m t : ℕ} (s : PASnapshot m (t + 1)) (j : ℕ) :
    PMF (Fin j → Fin (t + 2)) := historyLaw (fun _ a ↦ paNextTarget s a) j

private theorem mass_prefix {m t j : ℕ} (s : PASnapshot m (t + 1)) (a : Fin j → VNew t) :
    paTargetHistory s j a = historyMass (fun _ b ↦ paNextTarget s b) a := rfl

private theorem snoc_mass {m t j : ℕ} (s : PASnapshot m (t + 1)) (a : Fin j → VNew t) (v : VNew t) :
    paTargetHistory s (j + 1) (Fin.snoc a v) = paTargetHistory s j a * paNextTarget s a v := by
  rw [mass_prefix, history_snoc, Fin.init_snoc, Fin.snoc_last, mass_prefix]

private theorem prefix_sum {α : Type*} [Fintype α] {j : ℕ} (f : (Fin (j + 1) → α) → ℝ) :
    ∑ a, f a = ∑ b : Fin j → α, ∑ v, f (Fin.snoc b v) := by
  let g := fun z : α × (Fin j → α) ↦ f (Fin.snoc z.2 z.1)
  calc
    _ = ∑ z, g z := Fintype.sum_equiv (Fin.snocEquiv (fun _ : Fin (j + 1) ↦ α)).symm f g
      (fun a ↦ by simp [g, Fin.snocEquiv])
    _ = _ := by rw [Fintype.sum_prod_type]; exact sum_comm

private theorem hit_snoc {α : Type*} [DecidableEq α] {j : ℕ} (a : Fin j → α) (v w : α) :
    hits (Fin.snoc a v) w = hits a w + if v = w then 1 else 0 := by
  simp only [hits, card_filter]; rw [Fin.sum_univ_castSucc]; simp

private theorem normalized {α : Type*} [Fintype α] (p : PMF α) : ∑ v, (p v).toReal = 1 := by
  have h := congrArg ENNReal.toReal p.tsum_coe
  simpa only [tsum_fintype, ENNReal.toReal_sum (fun x _ ↦ p.apply_ne_top x),
    ENNReal.toReal_one] using h

/-- **Expected growth of an old degree within a birth block.** Fix any old snapshot with
$E$ edges. After the first $j$ new edges, the expected degree of an old vertex of degree $d$
is $d\prod_{i=0}^{j-1}(1+1/(2(E+i)+1))$. Degrees count both ends of a loop. Taking $j=m$
gives the conditional expectation after the next arrival.

Source: B. Bollobás, O. Riordan, J. Spencer and G. Tusnády, *The degree sequence of a scale-free
random graph process*, [§2, p. 3, Eq. (1) and the sequential rule](https://cs.nyu.edu/~spencer/papers/belariordanpapersubm.pdf#page=10),
for the local probabilities. The exact conditional expectation product is not stated there
and is proved here. -/
theorem paTargetHistory_mean_old_degree {m t : ℕ} (s : PASnapshot m (t + 1))
    (v : Fin (t + 1)) (j : ℕ) :
    (∑ a : Fin j → Fin (t + 2), (paTargetHistory s j a).toReal *
      ((paDegree s v : ℝ) + (univ.filter (fun i ↦ a i = paVertEmbed v)).card)) =
    (paDegree s v : ℝ) * ∏ i ∈ range j, (1 + 1 / ((2 * (m * (t + 1) + i) + 1 : ℕ) : ℝ)) := by
  let w := paVertEmbed v
  let D := fun {j : ℕ} (a : Fin j → VNew t) ↦ (paDegree s v : ℝ) + (hits a w : ℝ)
  induction j with
  | zero => simp [paTargetHistory, historyLaw, historyMass, PMF.ofFintype_apply]
  | succ j ih =>
    let W : ℝ := ((2 * (m * (t + 1) + j) + 1 : ℕ) : ℝ)
    have one (a : Fin j → VNew t) : (paNextTarget s a w).toReal = D a / W := by
      rw [(paNextTarget_weights s a).1 v, ENNReal.toReal_div, ENNReal.toReal_natCast,
        ENNReal.toReal_natCast]
      rw [Nat.cast_add]
    have add (a : Fin j → VNew t) (u : VNew t) :
        D (Fin.snoc a u) = D a + if u = w then 1 else 0 := by
      change _ + (hits (Fin.snoc a u) w : ℝ) = _; rw [hit_snoc, Nat.cast_add]; split <;> ring
    have inner (a : Fin j → VNew t) :
        ∑ u : VNew t, (paTargetHistory s (j + 1) (Fin.snoc a u)).toReal * D (Fin.snoc a u) =
          (paTargetHistory s j a).toReal * D a * (1 + 1 / W) := by
      simp_rw [snoc_mass, ENNReal.toReal_mul, add, mul_assoc, mul_add, mul_ite, mul_one, mul_zero]
      rw [sum_add_distrib, ← mul_sum, ← sum_mul, normalized, one_mul, sum_ite_eq' univ w]
      simp only [mem_univ, ite_true]; rw [one]; ring
    change (∑ a, (paTargetHistory s (j + 1) a).toReal * D a) = _
    rw [prefix_sum]; simp_rw [inner]; rw [← sum_mul]; change _ * (1 + 1 / W) = _
    rw [show (∑ a, (paTargetHistory s j a).toReal * D a) = _ from ih, prod_range_succ]; ring

/-- **Factorization of target histories and graph transitions.** Appending a target to an
ordered prefix multiplies its mass by the current target probability. For two snapshots
that agree on all old edges and whose new edges start at the arriving vertex, the later
graph mass is the earlier graph mass times the mass of its ordered target sequence.
This identity also applies when the earlier graph has probability zero.

Source: B. Bollobás, O. Riordan, J. Spencer and G. Tusnády, *The degree sequence of a scale-free
random graph process*, [§2, p. 3 following Eq. (1)](https://cs.nyu.edu/~spencer/papers/belariordanpapersubm.pdf#page=10),
for the sequential attachment rule. The two finite mass identities are derived here. -/
theorem paTargetHistory_transition {m t : ℕ} (hm : 1 ≤ m) (s : PASnapshot m (t + 1)) :
    (∀ (j : ℕ) (a : Fin j → Fin (t + 2)) (v : Fin (t + 2)),
      paTargetHistory s (j + 1) (Fin.snoc a v) = paTargetHistory s j a * paNextTarget s a v) ∧
    ∀ u : PASnapshot m (t + 2), IsExtension s u → NewEdgesOriented (m := m) (t := t) u →
      (barabasiAlbert m hm).val (t + 1) u = (barabasiAlbert m hm).val t s *
        paTargetHistory s m (fun j ↦ u.2 (paNewEdge j)) := by
  refine ⟨fun _ ↦ snoc_mass s, ?_⟩
  intro u old dir
  rw [(barabasiAlbert m hm).property.2.1 t s u old dir, mass_prefix, weight_eq, recover old dir]

private theorem reindex_degree {V A B : Type*} [Fintype A] [Fintype B] (e : A ≃ B)
    (x y : B → V) (v : V) :
    EndpointMapMultigraph.degreeWithin (fun a ↦ x (e a)) (fun a ↦ y (e a)) univ v =
      EndpointMapMultigraph.degreeWithin x y univ v := by
  classical
  simp only [degree_hits, card_filter]
  exact congrArg₂ Nat.add (Fintype.sum_equiv e _ _ (fun _ ↦ rfl))
    (Fintype.sum_equiv e _ _ (fun _ ↦ rfl))

private theorem extended_degree {m t : ℕ} (s : PASnapshot m (t + 1))
    (a : Fin m → Fin (t + 2)) (v : Fin (t + 1)) :
    paDegree (extendSnapshot s a) (paVertEmbed v) = paDegree s v + hits a (paVertEmbed v) := by
  apply (reindex_degree (finCongr (length_eq m t).symm) (partialEnds s a).1
    (partialEnds s a).2 (paVertEmbed v)).trans
  simpa only [weightAt, not_last, ite_false, Nat.add_zero, paDegree] using old_weight s a v

private theorem expected_advance {m t : ℕ} (P : PMF (PASnapshot m (t + 1))) (v : Fin (t + 1)) :
    (advance P).expect (fun u ↦ (paDegree u (paVertEmbed v) : ℝ)) =
      P.expect (fun s ↦ (paDegree s v : ℝ)) *
        ∏ i ∈ range m, (1 + 1 / ((2 * (m * (t + 1) + i) + 1 : ℕ) : ℝ)) := by
  rw [advance, PMF.expect_map, PMF.expect_eq_sum, Fintype.sum_prod_type, PMF.expect_eq_sum, sum_mul]
  apply sum_congr rfl; intro s _
  simp only [joint, PMF.ofFintype_apply, ENNReal.toReal_mul, Function.comp_apply, extended_degree,
    Nat.cast_add, mul_assoc]
  rw [← mul_sum]; congr 1
  simpa only [Nat.cast_add, paTargetHistory] using paTargetHistory_mean_old_degree s v m

/-- **Expected seed degree after any number of LCD arrivals.** Starting with $m\ge1$ loops at
vertex zero, its expected degree after $t$ further vertices arrive is $2m$ times the product
of $1+1/(2e+1)$ over the edge counts $e=m,m+1,\ldots,m(t+1)-1$. The expectation is over the
full graph law; it includes histories with loops and parallel edges. For $t=0$ the product is one.

Source: B. Bollobás, O. Riordan, J. Spencer and G. Tusnády, *The degree sequence of a scale-free
random graph process*, [§2, p. 3, Eq. (1) and the sequential rule](https://cs.nyu.edu/~spencer/papers/belariordanpapersubm.pdf#page=10),
for the growth rule. The finite product for the expected seed degree is proved here. -/
theorem barabasiAlbert_mean_seed_degree (m : ℕ) (hm : 1 ≤ m) (t : ℕ) :
    ((barabasiAlbert m hm).val t).expect (fun s ↦ (paDegree s 0 : ℝ)) =
      (2 * (m : ℝ)) * ∏ b ∈ range t, ∏ i ∈ range m,
        (1 + 1 / ((2 * (m * (b + 1) + i) + 1 : ℕ) : ℝ)) := by
  induction t with
  | zero =>
    rw [(barabasiAlbert m hm).property.1, PMF.expect_eq_sum]
    simp [PMF.pure_apply, apply_ite ENNReal.toReal, ite_mul, paDegree,
      EndpointMapMultigraph.degreeWithin, two_mul]
  | succ t ih =>
    have step : (barabasiAlbert m hm).val (t + 1) = advance ((barabasiAlbert m hm).val t) := by
      cases m with
      | zero => omega
      | succ k => rfl
    have grow := expected_advance ((barabasiAlbert m hm).val t) 0
    change _ = ((barabasiAlbert m hm).val t).expect (fun s ↦ (paDegree s 0 : ℝ)) * _ at grow
    rw [step, show (0 : Fin (t + 2)) = paVertEmbed (0 : Fin (t + 1)) from rfl,
      grow, ih, prod_range_succ, mul_assoc]

end MathlibExt.GraphTheory.BarabasiAlbertWanted
