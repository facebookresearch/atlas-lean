/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import MathlibExt.Combinatorics.SimpleGraph.EdgeIndexedMultigraph

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Steffen's circular flow conjecture for `(2t + 1)`-graphs is false

We prove `circularFlowOddRegularGraphs_refuted`: Steffen's conjecture
`circularFlowOddRegularGraphs` fails for `t = 6`. The witness is an explicit `13`-regular
multigraph, a variant of the construction of Han, Li, Wu and Zhang that Mattiolo and Steffen
use. Its vertices are a centre `w`, vertices `c i` for `i : Fin 13`, and for each `i` twelve
vertices `k i a` (`a : Fin 12`) forming gadget `i`. Gadget `i` is a complete graph on its twelve
vertices in which the edges of the two triangles on `0, 1, 2` and on `3, 4, 5` are doubled; each
of its vertices `6, …, 11` is joined once to `c i` and once to `c (i + 1)`. Finally `w` is joined
once to every `c i`.

* An explicit `13`-edge-colouring, invariant under `i ↦ i + 1` up to a shift of the colours, gives
  every vertex exactly one edge of each colour. Hence the graph is `13`-regular, and every vertex
  set of odd size is left by an edge of each colour, so it is a `13`-graph.
* Given a nowhere-zero `r`-flow with `r < 7/3 + 1/1000`, orient every edge along its positive flow
  and let `s v` be the number of edges leaving `v` minus the number entering it. Comparing the
  conservation law with the bounds `1 ≤ |φ e| ≤ r - 1` gives `7 |∑ v ∈ X, s v| ≤ |∂(X)|` for
  every vertex set `X` with `|∂(X)| ≤ 100`, and `∑ v ∈ X, s v ≡ |∂(X)| (mod 2)`. So `s v = ±1`;
  each gadget is left by `12` edges, so its values of `s` add up to `0`. If `c i` and
  `c (i + 1)` had the same sign `σ`, the set made of them, gadget `i`, and the vertices of sign
  `σ` in gadgets `i - 1` and `i + 1` would have `s`-sum `14 σ` and at most `95` boundary edges.
  Hence `s (c (i + 1)) = - s (c i)` for every `i`, so the sum of `s (c i)` over `i : Fin 13` is
  `0`, although it is a sum of thirteen odd numbers.

Therefore every `r` admitting a nowhere-zero `r`-flow is at least `7/3 + 1/1000 > 2 + 2/6`.

## References

- Open Problem Garden, Circular flow numbers of r-graphs (node 59997; E. Steffen),
  http://www.openproblemgarden.org/op/circular_flow_numbers_of_r_graphs.
- D. Mattiolo and E. Steffen, Edge colorings and circular flows on regular graphs, J. Graph Theory
  99 (2022), 399-413, doi:10.1002/jgt.22746; arXiv:2001.02484, Section 3.
- M. Han, J. Li, Y. Wu, C.-Q. Zhang, Counterexamples to Jaeger's Circular Flow Conjecture,
  J. Combin. Theory Ser. B 131 (2018), 1-11, https://doi.org/10.1016/j.jctb.2018.01.002.
-/

@[expose] public section

namespace MathlibExt.GraphTheory.CircularFlowOddRegularGraphsOpenGardenProblem59997Wanted

open SimpleGraph

/-- The number `|∂(X)|` of edges of the multigraph `M` with exactly one end in `X`, as a
`Set.ncard`: it is `0` when infinitely many edges cross `X`. -/
noncomputable def cutSize {V E : Type} (M : EdgeIndexedMultigraph V E) (X : Set V) : ℕ :=
  {e | ∃ u ∈ M.ends e, ∃ w ∈ M.ends e, u ∈ X ∧ w ∉ X}.ncard

/-- `M` is an `r`-graph: `r`-regular, with `|∂(X)| ≥ r` for every finite vertex set `X` of odd
size. Degrees (`M.degree v`) and cut sizes (`cutSize M X`) are natural cardinalities
(`Set.ncard`), so they are `0` when infinite. -/
def IsRGraph {V E : Type} (M : EdgeIndexedMultigraph V E) (r : ℕ) : Prop :=
  (∀ v, M.degree v = r) ∧ ∀ X : Finset V, Odd X.card → r ≤ cutSize M X

open Classical in
/-- A nowhere-zero `r`-flow on `M`: an orientation, given by the head `head e ∈ ends e` of each
edge, and values `φ e` with `1 ≤ |φ e| ≤ r - 1` such that at every vertex the values on entering
edges and on leaving edges have the same sum. -/
def HasNowhereZeroFlow {V E : Type} [Fintype E] (M : EdgeIndexedMultigraph V E) (r : ℝ) : Prop :=
  ∃ (head : E → V) (φ : E → ℝ), (∀ e, head e ∈ M.ends e) ∧ (∀ e, 1 ≤ |φ e| ∧ |φ e| ≤ r - 1) ∧
    ∀ v, (∑ e, if head e = v then φ e else 0) =
      ∑ e, if v ∈ M.ends e ∧ head e ≠ v then φ e else 0

/-- Steffen's conjecture: for every integer `t > 1`, every `(2t + 1)`-graph `G` (finite, loopless,
parallel edges allowed) has circular flow number `F_c(G) = inf {r | G has a nowhere-zero r-flow}`
at most `2 + 2 / t`. -/
def circularFlowOddRegularGraphs : Prop :=
  ∀ (t : ℕ), 1 < t → ∀ (V E : Type) [Fintype V] [Fintype E] (M : EdgeIndexedMultigraph V E),
    IsRGraph M (2 * t + 1) →
      {r : ℝ | HasNowhereZeroFlow M r}.Nonempty ∧
        sInf {r : ℝ | HasNowhereZeroFlow M r} ≤ 2 + 2 / (t : ℝ)

/-- The cut size of a finite vertex set, as the cardinality of a `Finset` of edges. -/
private theorem cutSize_eq_card {V E : Type} [Fintype E]
    (M : EdgeIndexedMultigraph V E) (X : Finset V)
    [DecidablePred fun e => ∃ u ∈ M.ends e, ∃ w ∈ M.ends e, u ∈ X ∧ w ∉ X] :
    cutSize M X =
      (Finset.univ.filter fun e => ∃ u ∈ M.ends e, ∃ w ∈ M.ends e, u ∈ X ∧ w ∉ X).card := by
  rw [cutSize, ← Set.ncard_coe_finset]
  congr 1
  ext e
  simp

/-- From a nowhere-zero `r`-flow with `r < 7/3 + 1/1000` we get integers `s v` (edges leaving `v`
minus edges entering `v`, each edge oriented along its positive flow) such that, for every finite
vertex set `X` with `|∂(X)| ≤ 100`, `7 |∑ v ∈ X, s v| ≤ |∂(X)|` and `∑ v ∈ X, s v + |∂(X)|` is
even. -/
private theorem flow_ineq {V E : Type} [Fintype E]
    (M : EdgeIndexedMultigraph V E) {r : ℝ} (hr : r < 7 / 3 + 1 / 1000)
    (hflow : HasNowhereZeroFlow M r) :
    ∃ s : V → ℤ, ∀ X : Finset V, cutSize M X ≤ 100 →
      7 * |∑ v ∈ X, s v| ≤ (cutSize M X : ℤ) ∧ Even (∑ v ∈ X, s v + cutSize M X) := by
  classical
  obtain ⟨head, φ, hhead, hφ, hcons⟩ := hflow
  set tail : E → V := fun e => Sym2.Mem.other (hhead e) with htail
  have hends : ∀ e, M.ends e = s(head e, tail e) := fun e => (Sym2.other_spec (hhead e)).symm
  have hne : ∀ e, head e ≠ tail e := by
    intro e h
    apply M.loopless e (head e)
    rw [hends e, ← h]
  let σ : E → ℤ := fun e => if 0 < φ e then 1 else -1
  let δ : Finset V → E → ℤ := fun X e =>
    (if tail e ∈ X then 1 else 0) - (if head e ∈ X then 1 else 0)
  refine ⟨fun v => ∑ e, σ e * δ {v} e, ?_⟩
  intro X hX
  have hδsum : ∀ (c : E → ℤ), ∑ v ∈ X, ∑ e, c e * δ {v} e = ∑ e, c e * δ X e := by
    intro c
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    simp only [δ, Finset.mem_singleton, Finset.sum_sub_distrib, Finset.sum_ite_eq]
  have hcons' : ∀ v, ∑ e, φ e * (δ {v} e : ℝ) = 0 := by
    intro v
    have h := hcons v
    have hiff : ∀ e, (v ∈ M.ends e ∧ head e ≠ v) ↔ tail e = v := by
      intro e
      rw [hends e, Sym2.mem_iff]
      constructor
      · rintro ⟨rfl | rfl, h2⟩
        · exact absurd rfl h2
        · rfl
      · rintro rfl
        exact ⟨Or.inr rfl, hne e⟩
    simp only [hiff] at h
    simp only [δ, Finset.mem_singleton]
    have : ∀ e, φ e * (((if tail e = v then 1 else 0) - (if head e = v then 1 else 0) : ℤ) : ℝ) =
        (if tail e = v then φ e else 0) - (if head e = v then φ e else 0) := by
      intro e
      split_ifs <;> simp
    simp only [this, Finset.sum_sub_distrib]
    rw [← h, sub_self]
  have hzero : ∑ e, φ e * (δ X e : ℝ) = 0 := by
    have : ∀ e, φ e * (δ X e : ℝ) = ∑ v ∈ X, φ e * (δ {v} e : ℝ) := by
      intro e
      rw [← Finset.mul_sum]
      congr 1
      simp only [δ, Finset.mem_singleton]
      push_cast
      simp only [Finset.sum_sub_distrib, Finset.sum_ite_eq]
    rw [Finset.sum_congr rfl fun e _ => this e, Finset.sum_comm]
    exact Finset.sum_eq_zero fun v _ => hcons' v
  have hcross : ∀ e, (∃ u ∈ M.ends e, ∃ w ∈ M.ends e, u ∈ X ∧ w ∉ X) ↔ δ X e ≠ 0 := by
    intro e
    rw [hends e]
    simp only [Sym2.mem_iff, δ]
    constructor
    · rintro ⟨u, hu, w, hw, huX, hwX⟩
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      · exact absurd huX hwX
      · simp [huX, hwX]
      · simp [huX, hwX]
      · exact absurd huX hwX
    · intro h
      by_cases h1 : tail e ∈ X <;> by_cases h2 : head e ∈ X
      · simp [h1, h2] at h
      · exact ⟨tail e, Or.inr rfl, head e, Or.inl rfl, h1, h2⟩
      · exact ⟨head e, Or.inl rfl, tail e, Or.inr rfl, h2, h1⟩
      · simp [h1, h2] at h
  have hcut : (cutSize M X : ℤ) = ∑ e, |δ X e| := by
    rw [cutSize_eq_card, Finset.card_filter]
    push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    have hce := hcross e
    have hδabs : δ X e = 0 ∨ |δ X e| = 1 := by simp only [δ]; split_ifs <;> simp
    split_ifs with hc
    · rcases hδabs with h0 | h1
      · exact absurd h0 (hce.mp hc)
      · exact h1.symm
    · have : δ X e = 0 := by by_contra h'; exact hc (hce.mpr h')
      simp [this]
  have hs : ∑ v ∈ X, ∑ e, σ e * δ {v} e = ∑ e, σ e * δ X e := hδsum σ
  rw [hs, hcut]
  constructor
  · -- real estimate
    have hC : (∑ e, |δ X e| : ℤ) ≤ 100 := by rw [← hcut]; exact_mod_cast hX
    have hbound : ∀ e, |(σ e : ℝ) - 6 / 7 * φ e| ≤ 1 / 7 + 1 / 1000 := by
      intro e
      obtain ⟨h1, h2⟩ := hφ e
      simp only [σ]
      by_cases hp : 0 < φ e
      · rw [abs_of_pos hp] at h1 h2
        simp only [hp, ite_true]
        rw [abs_le]; push_cast; constructor <;> linarith
      · simp only [hp, ite_false]
        push Not at hp
        rw [abs_of_nonpos hp] at h1 h2
        rw [abs_le]; push_cast; constructor <;> linarith
    have hδabs : ∀ e, |δ X e| ≤ 1 := by
      intro e; simp only [δ]; split_ifs <;> simp
    have hT : ((∑ e, σ e * δ X e : ℤ) : ℝ) = ∑ e, (δ X e : ℝ) * ((σ e : ℝ) - 6 / 7 * φ e) := by
      have : ∑ e, (δ X e : ℝ) * ((σ e : ℝ) - 6 / 7 * φ e) =
          ∑ e, (σ e : ℝ) * δ X e - 6 / 7 * ∑ e, φ e * (δ X e : ℝ) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun e _ => ?_
        ring
      rw [this, hzero]
      push_cast
      ring
    have hle : |((∑ e, σ e * δ X e : ℤ) : ℝ)| ≤ (∑ e, |δ X e| : ℤ) * (1 / 7 + 1 / 1000) := by
      rw [hT]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      push_cast
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun e _ => ?_
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hbound e) (abs_nonneg _)
    have hC' : ((∑ e, |δ X e| : ℤ) : ℝ) ≤ 100 := by exact_mod_cast hC
    have hlt : ((7 * |∑ e, σ e * δ X e| : ℤ) : ℝ) < ((∑ e, |δ X e| : ℤ) : ℝ) + 1 := by
      push_cast
      push_cast at hle
      have h0 : (0 : ℝ) ≤ ∑ e, (|δ X e| : ℝ) := Finset.sum_nonneg fun e _ => abs_nonneg _
      push_cast at hC'
      linarith
    have hlt' : 7 * |∑ e, σ e * δ X e| < ∑ e, |δ X e| + 1 := by exact_mod_cast hlt
    omega
  · rw [← Finset.sum_add_distrib]
    refine Finset.sum_induction _ Even (fun _ _ => Even.add) ⟨0, rfl⟩ fun e _ => ?_
    simp only [σ, δ]
    split_ifs <;> decide

/-- If an edge colouring with `n` colours gives every vertex exactly one edge of each colour, then
the multigraph is an `n`-graph: every vertex has degree `n`, and every vertex set of odd size is
left by an edge of each colour. -/
private theorem isRGraph_of_coloring {V E : Type} [Finite E]
    (M : EdgeIndexedMultigraph V E) (n : ℕ) (col : E → Fin n)
    (h : ∀ v (k : Fin n), ∃! e, v ∈ M.ends e ∧ col e = k) : IsRGraph M n := by
  classical
  let _ := Fintype.ofFinite E
  constructor
  · intro v
    rw [EdgeIndexedMultigraph.degree]
    have hbij : Function.Bijective (fun e : {e | M.Inc v e} => col e.1) := by
      constructor
      · rintro ⟨e1, h1⟩ ⟨e2, h2⟩ heq
        exact Subtype.ext ((h v (col e1)).unique ⟨h1, rfl⟩ ⟨h2, heq.symm⟩)
      · intro k
        obtain ⟨e, ⟨he, hc⟩, _⟩ := h v k
        exact ⟨⟨e, he⟩, hc⟩
    rw [← Nat.card_coe_set_eq, Nat.card_eq_of_bijective _ hbij, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  · intro X hX
    rw [cutSize_eq_card]
    have hex : ∀ k : Fin n, ∃ e, (∃ u ∈ M.ends e, ∃ w ∈ M.ends e, u ∈ X ∧ w ∉ X) ∧ col e = k := by
      intro k
      by_contra hno
      push Not at hno
      have hcount : ∑ v ∈ X, ∑ e, (if v ∈ M.ends e ∧ col e = k then 1 else 0) = X.card := by
        rw [Finset.card_eq_sum_ones]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [← Finset.card_filter, Finset.card_eq_one]
        obtain ⟨e, he, hu⟩ := h v k
        exact ⟨e, by ext x; simpa using ⟨fun hx => hu x hx, fun hx => hx ▸ he⟩⟩
      rw [Finset.sum_comm] at hcount
      have heven : Even (∑ e, ∑ v ∈ X, (if v ∈ M.ends e ∧ col e = k then 1 else 0)) := by
        refine Finset.sum_induction _ Even (fun _ _ => Even.add) ⟨0, rfl⟩ fun e _ => ?_
        by_cases hc : col e = k
        · simp only [hc, and_true]
          induction hab : M.ends e using Sym2.inductionOn with
          | _ a b =>
            have hab' : a ≠ b := by
              rintro rfl
              exact M.loopless e a hab
            have hsplit : ∀ v, (if v ∈ s(a, b) then 1 else 0) =
                (if a = v then 1 else 0) + (if b = v then 1 else 0) := by
              intro v
              simp only [Sym2.mem_iff]
              by_cases hva : v = a
              · subst hva
                simp [hab', Ne.symm hab']
              · by_cases hvb : v = b
                · subst hvb
                  simp [hva, Ne.symm hva]
                · simp [hva, hvb, Ne.symm hva, Ne.symm hvb]
            have ha : a ∈ M.ends e := by rw [hab]; exact Sym2.mem_mk_left a b
            have hb : b ∈ M.ends e := by rw [hab]; exact Sym2.mem_mk_right a b
            simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq]
            by_cases haX : a ∈ X <;> by_cases hbX : b ∈ X
            · simp [haX, hbX]
            · exact absurd hc (hno e ⟨a, ha, b, hb, haX, hbX⟩)
            · exact absurd hc (hno e ⟨b, hb, a, ha, hbX, haX⟩)
            · simp [haX, hbX]
        · simp [hc]
      rw [hcount] at heven
      exact (Nat.not_even_iff_odd.mpr hX) heven
    choose f hf using hex
    have hinj : Function.Injective f := fun k1 k2 h12 => by rw [← (hf k1).2, ← (hf k2).2, h12]
    calc n = (Finset.univ.image f).card := by
          rw [Finset.card_image_of_injective _ hinj]; simp
      _ ≤ _ := Finset.card_le_card (by
          intro e he
          simp only [Finset.mem_image, Finset.mem_univ, true_and] at he
          obtain ⟨k, rfl⟩ := he
          simpa using (hf k).1)

/-! ### The concrete graph -/

/-- The local vertices of a gadget: its twelve vertices `K a` and the vertices `U`, `Vt`, `W`,
which become `c i`, `c (i + 1)` and the centre `w`. -/
private inductive LV | K (a : Fin 12) | U | Vt | W
  deriving DecidableEq

/-- The edges `{a, b}` with `a < b` of the complete graph on twelve vertices. -/
private abbrev CliqueE := {p : Fin 12 × Fin 12 // p.1 < p.2}
/-- The local edges of a gadget: clique edges, the six doubled triangle edges, the edges from `U`
and from `Vt` to the vertices `6, …, 11`, and the edge from `U` to `W`. -/
private abbrev LE := CliqueE ⊕ Fin 6 ⊕ Fin 6 ⊕ Fin 6 ⊕ Unit

/-- The six extra edges: the triangles on `0, 1, 2` and on `3, 4, 5`. -/
private def triE : Fin 6 → Fin 12 × Fin 12
  | 0 => (0, 1) | 1 => (1, 2) | 2 => (0, 2) | 3 => (3, 4) | 4 => (4, 5) | 5 => (3, 5)

/-- The vertices `6, …, 11` of a gadget, which are joined to `U` and to `Vt`. -/
private def aIdx (a : Fin 6) : Fin 12 := ⟨a.val + 6, by omega⟩

/-- The ends of a local edge. -/
private def lends : LE → LV × LV
  | .inl p => (.K p.1.1, .K p.1.2)
  | .inr (.inl t) => (.K (triE t).1, .K (triE t).2)
  | .inr (.inr (.inl a)) => (.U, .K (aIdx a))
  | .inr (.inr (.inr (.inl a))) => (.Vt, .K (aIdx a))
  | .inr (.inr (.inr (.inr _))) => (.U, .W)

/-- The colours of the clique edges `{a, b}` with `a < b` (entries with `a ≥ b` are unused). -/
private def clTab : Fin 12 → Fin 12 → Fin 13 :=
  ![![0, 0, 3, 4, 6, 9, 11, 1, 10, 12, 5, 8],
    ![0, 0, 8, 12, 11, 4, 7, 9, 3, 6, 10, 5],
    ![0, 0, 0, 2, 4, 0, 9, 6, 11, 5, 12, 10],
    ![0, 0, 0, 0, 3, 8, 10, 7, 6, 11, 1, 9],
    ![0, 0, 0, 0, 0, 12, 5, 2, 9, 1, 8, 7],
    ![0, 0, 0, 0, 0, 0, 6, 11, 1, 3, 7, 2],
    ![0, 0, 0, 0, 0, 0, 0, 12, 0, 4, 3, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 5, 8, 0, 3],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 2, 4],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 11],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- The colour of a local edge; the edge `(i, j)` of the graph gets colour `lcol j + i`. -/
private def lcol : LE → Fin 13
  | .inl p => clTab p.1.1 p.1.2
  | .inr (.inl t) => ![2, 1, 7, 0, 10, 5] t
  | .inr (.inr (.inl a)) => ![2, 4, 8, 10, 6, 12] a
  | .inr (.inr (.inr (.inl a))) => ![8, 10, 12, 2, 4, 6] a
  | .inr (.inr (.inr (.inr _))) => 0

/-- The local vertex `l` is an end of the local edge `j`. -/
private def lmem (l : LV) (j : LE) : Prop := (lends j).1 = l ∨ (lends j).2 = l

private instance (l : LV) : DecidablePred (lmem l) := fun j => by unfold lmem; infer_instance

/-- Vertices: `none` is the centre `w`, `some (i, none)` is `c i` and `some (i, some a)` is the
vertex `a` of gadget `i`. -/
private abbrev CVert := Option (Fin 13 × Option (Fin 12))
/-- Edges: the local edge `j` of gadget `i`. -/
private abbrev CEdge := Fin 13 × LE

/-- The vertex of the graph that the local vertex `l` of gadget `i` denotes. -/
private def shift (i : Fin 13) : LV → CVert
  | .K a => some (i, some a)
  | .U => some (i, none)
  | .Vt => some (i + 1, none)
  | .W => none

private theorem lends_ne : ∀ j : LE, (lends j).1 ≠ (lends j).2 := by decide

private theorem fin13_facts : ∀ i : Fin 13, i + 1 ≠ i ∧ i - 1 ≠ i ∧ i + 1 ≠ i - 1 ∧ i + 1 + 1 ≠ i ∧
    i + 1 + 1 ≠ i + 1 ∧ i - 1 + 1 = i ∧ i - 1 + 1 ≠ i + 1 := by decide

private theorem shift_inj (i : Fin 13) {l l' : LV} (h : shift i l = shift i l') : l = l' := by
  cases l <;> cases l' <;> simp_all [shift, (fin13_facts i).1, Ne.symm (fin13_facts i).1]

/-- The `13`-graph with no nowhere-zero `r`-flow for `r < 7/3 + 1/1000`. -/
private def cexGraph : EdgeIndexedMultigraph CVert CEdge where
  ends e := s(shift e.1 (lends e.2).1, shift e.1 (lends e.2).2)
  loopless e v h := by
    have h' : shift e.1 (lends e.2).1 = shift e.1 (lends e.2).2 := by
      rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2]
    exact lends_ne e.2 (shift_inj e.1 h')

/-- The edge colouring: the local colour shifted by the gadget index. -/
private def col (e : CEdge) : Fin 13 := lcol e.2 + e.1

private theorem mem_cexGraph_ends {x : CVert} {e : CEdge} :
    x ∈ cexGraph.ends e ↔ shift e.1 (lends e.2).1 = x ∨ shift e.1 (lends e.2).2 = x := by
  simp [cexGraph, Sym2.mem_iff, eq_comm]

private theorem shift_eq_k {i i' : Fin 13} {a : Fin 12} {l : LV} :
    shift i' l = some (i, some a) ↔ i' = i ∧ l = .K a := by
  cases l <;> simp [shift]

private theorem shift_eq_c {i i' : Fin 13} {l : LV} :
    shift i' l = some (i, none) ↔ (i' = i ∧ l = .U) ∨ (i' + 1 = i ∧ l = .Vt) := by
  cases l <;> simp [shift]

private theorem shift_eq_w {i' : Fin 13} {l : LV} : shift i' l = none ↔ l = .W := by
  cases l <;> simp [shift]

private theorem mem_k {i : Fin 13} {a : Fin 12} {e : CEdge} :
    some (i, some a) ∈ cexGraph.ends e ↔ e.1 = i ∧ lmem (.K a) e.2 := by
  simp only [mem_cexGraph_ends, shift_eq_k, lmem, ← and_or_left]

private theorem mem_c {i : Fin 13} {e : CEdge} :
    some (i, none) ∈ cexGraph.ends e ↔ (e.1 = i ∧ lmem .U e.2) ∨ (e.1 + 1 = i ∧ lmem .Vt e.2) := by
  simp only [mem_cexGraph_ends, shift_eq_c, lmem]
  tauto

private theorem mem_w {e : CEdge} : none ∈ cexGraph.ends e ↔ lmem .W e.2 := by
  simp only [mem_cexGraph_ends, shift_eq_w, lmem]

private theorem existsUnique_of_card {α : Type} [Fintype α] {p : α → Prop} [DecidablePred p]
    (h : (Finset.univ.filter p).card = 1) : ∃! x, p x := by
  simpa using Finset.card_eq_one_iff_existsUnique.mp h

private theorem card_kColour : ∀ a : Fin 12, ∀ k : Fin 13,
    (Finset.univ.filter (fun j : LE => lmem (.K a) j ∧ lcol j = k)).card = 1 := by
  decide

private theorem card_cColour : ∀ k : Fin 13, (Finset.univ.filter
    (fun j : LE => (lmem .U j ∧ lcol j = k) ∨ (lmem .Vt j ∧ lcol j = k + 1))).card = 1 := by
  decide

private theorem not_lmem_U_Vt : ∀ j : LE, ¬ (lmem .U j ∧ lmem .Vt j) := by decide

private theorem lmem_W_iff : ∀ j : LE, lmem .W j ↔ j = .inr (.inr (.inr (.inr ()))) := by decide

private theorem col_unique : ∀ (v : CVert) (k : Fin 13), ∃! e, v ∈ cexGraph.ends e ∧ col e = k := by
  intro v k
  rcases v with _ | ⟨i, _ | a⟩
  · refine ⟨(k, .inr (.inr (.inr (.inr ())))),
      ⟨mem_w.mpr ((lmem_W_iff _).mpr rfl), by simp [col, lcol]⟩, ?_⟩
    rintro ⟨i', j⟩ ⟨hm, hc⟩
    have hj := (lmem_W_iff j).mp (mem_w.mp hm)
    subst hj
    simp only [col, lcol, zero_add] at hc
    rw [hc]
  · obtain ⟨j, hj, hu⟩ := existsUnique_of_card (card_cColour (k - i))
    rcases hj with ⟨hU, hc⟩ | ⟨hV, hc⟩
    · refine ⟨(i, j), ⟨mem_c.mpr (Or.inl ⟨rfl, hU⟩), by simp [col, hc]⟩, ?_⟩
      rintro ⟨i', j'⟩ ⟨hm, hc'⟩
      simp only [col] at hc'
      rcases mem_c.mp hm with ⟨hi, hU'⟩ | ⟨hi, hV'⟩
      · simp only at hi
        subst hi
        rw [hu j' (Or.inl ⟨hU', by rw [← hc']; abel⟩)]
      · simp only at hi
        have hj' := hu j' (Or.inr ⟨hV', by rw [← hc', ← hi]; abel⟩)
        subst hj'
        exact absurd ⟨hU, hV'⟩ (not_lmem_U_Vt j')
    · refine ⟨(i - 1, j), ⟨mem_c.mpr (Or.inr ⟨by simp, hV⟩), by simp [col, hc]⟩, ?_⟩
      rintro ⟨i', j'⟩ ⟨hm, hc'⟩
      simp only [col] at hc'
      rcases mem_c.mp hm with ⟨hi, hU'⟩ | ⟨hi, hV'⟩
      · simp only at hi
        subst hi
        have hj' := hu j' (Or.inl ⟨hU', by rw [← hc']; abel⟩)
        subst hj'
        exact absurd ⟨hU', hV⟩ (not_lmem_U_Vt j')
      · simp only at hi
        have hi' : i' = i - 1 := by rw [← hi]; abel
        subst hi'
        rw [hu j' (Or.inr ⟨hV', by rw [← hc']; abel⟩)]
  · obtain ⟨j, ⟨hm, hc⟩, hu⟩ := existsUnique_of_card (card_kColour a (k - i))
    refine ⟨(i, j), ⟨mem_k.mpr ⟨rfl, hm⟩, by simp [col, hc]⟩, ?_⟩
    rintro ⟨i', j'⟩ ⟨hm', hc'⟩
    obtain ⟨hi, hm''⟩ := mem_k.mp hm'
    simp only at hi
    subst hi
    simp only [col] at hc'
    rw [hu j' ⟨hm'', by rw [← hc']; abel⟩]

private theorem cexGraph_isRGraph : IsRGraph cexGraph 13 :=
  isRGraph_of_coloring cexGraph 13 col col_unique

/-! ### Cuts -/

/-- The local edge `j` has exactly one end satisfying `Q`. -/
private def lcross (Q : LV → Prop) (j : LE) : Prop :=
  (Q (lends j).1 ∧ ¬Q (lends j).2) ∨ (Q (lends j).2 ∧ ¬Q (lends j).1)

private instance (Q : LV → Prop) [DecidablePred Q] : DecidablePred (lcross Q) :=
  fun j => by unfold lcross; infer_instance

private theorem cexGraph_cross (X : Finset CVert) (e : CEdge) :
    (∃ u ∈ cexGraph.ends e, ∃ w ∈ cexGraph.ends e, u ∈ X ∧ w ∉ X) ↔
      lcross (fun l => shift e.1 l ∈ X) e.2 := by
  simp only [mem_cexGraph_ends, lcross]
  constructor
  · rintro ⟨u, hu, w, hw, huX, hwX⟩
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl <;> tauto
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨_, Or.inl rfl, _, Or.inr rfl, h1, h2⟩
    · exact ⟨_, Or.inr rfl, _, Or.inl rfl, h1, h2⟩

/-- The cut size of a vertex set, gadget by gadget. -/
private theorem cexGraph_cut (X : Finset CVert) :
    cutSize cexGraph X =
      ∑ i : Fin 13, (Finset.univ.filter (lcross fun l => shift i l ∈ X)).card := by
  classical
  rw [cutSize_eq_card, Finset.card_filter, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  have := cexGraph_cross X (i, j)
  by_cases h : lcross (fun l => shift i l ∈ X) j
  · simp only [h, this.mpr h, ite_true]
  · simp only [h, show ¬ (∃ u ∈ cexGraph.ends (i, j), ∃ w ∈ cexGraph.ends (i, j),
      u ∈ X ∧ w ∉ X) from
      fun h' => h (this.mp h'), ite_false]

private theorem lcount_congr {Q Q' : LV → Prop} [DecidablePred Q] [DecidablePred Q']
    (h : ∀ l, Q l ↔ Q' l) :
    (Finset.univ.filter (lcross Q)).card = (Finset.univ.filter (lcross Q')).card := by
  congr 1
  ext j
  simp [lcross, h]

private theorem lcount_false {Q : LV → Prop} [DecidablePred Q] (h : ∀ l, ¬ Q l) :
    (Finset.univ.filter (lcross Q)).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro j _ hj
  rcases hj with ⟨h1, _⟩ | ⟨h1, _⟩ <;> exact h _ h1

private theorem clique_le' (y : Fin 12 → Prop) [DecidablePred y] :
    (Finset.univ.filter fun p : CliqueE =>
      (y p.1.1 ∧ ¬ y p.1.2) ∨ (y p.1.2 ∧ ¬ y p.1.1)).card ≤ 36 := by
  set A := Finset.univ.filter y
  set B := Finset.univ.filter (fun a => ¬ y a)
  have hAB : A.card + B.card = 12 := by
    rw [Finset.card_filter_add_card_filter_not]; simp
  let f : CliqueE → Fin 12 × Fin 12 := fun p => if y p.1.1 then (p.1.1, p.1.2) else (p.1.2, p.1.1)
  have hle : (Finset.univ.filter fun p : CliqueE =>
      (y p.1.1 ∧ ¬ y p.1.2) ∨ (y p.1.2 ∧ ¬ y p.1.1)).card ≤ (A ×ˢ B).card := by
    apply Finset.card_le_card_of_injOn f
    · intro p hp
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
      simp only [Finset.coe_product, Set.mem_prod, Finset.coe_filter, A, B, Finset.mem_univ,
        true_and, Set.mem_ofPred_eq, f]
      rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · simp [h1, h2]
    · intro p hp q hq hpq
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp hq
      have hp2 := p.2
      have hq2 := q.2
      simp only [f] at hpq
      apply Subtype.ext
      by_cases hp1 : y p.1.1 <;> by_cases hq1 : y q.1.1 <;>
        simp only [hp1, hq1, ite_true, ite_false, Prod.mk.injEq] at hpq
      · exact Prod.ext hpq.1 hpq.2
      · exfalso
        rw [hpq.1, hpq.2] at hp2
        exact lt_asymm hp2 hq2
      · exfalso
        rw [← hpq.1, ← hpq.2] at hq2
        exact lt_asymm hp2 hq2
      · exact Prod.ext hpq.2 hpq.1
  rw [Finset.card_product] at hle
  have key : ∀ a < 13, a * (12 - a) ≤ 36 := by decide
  have : A.card * B.card ≤ 36 := by
    have hB : B.card = 12 - A.card := by omega
    rw [hB]
    exact key _ (by omega)
  exact le_trans hle this

private theorem clique_le (Q : LV → Prop) [DecidablePred Q] :
    (∑ p : CliqueE, if lcross Q (.inl p) then 1 else 0) ≤ 36 := by
  rw [← Finset.card_filter]
  have : (Finset.univ.filter fun p : CliqueE => lcross Q (.inl p)) =
      Finset.univ.filter (fun p : CliqueE =>
        (Q (.K p.1.1) ∧ ¬ Q (.K p.1.2)) ∨ (Q (.K p.1.2) ∧ ¬ Q (.K p.1.1))) :=
    Finset.filter_congr fun p _ => Iff.rfl
  rw [this]
  exact clique_le' (fun a => Q (.K a))

/-- If exactly one of `U` and `Vt` satisfies `Q`, then at most `47` local edges have exactly one end
satisfying `Q`: at most `36` clique edges, `4` triangle edges, `6` edges at `U` or `Vt` and the
edge `UW`. -/
private theorem lcount_le (Q : LV → Prop) [DecidablePred Q] (hQ : Q .U ↔ ¬ Q .Vt) :
    (Finset.univ.filter (lcross Q)).card ≤ 47 := by
  rw [Finset.card_filter]
  simp only [Fintype.sum_sum_type]
  have h1 := clique_le Q
  have h2 : (∑ t : Fin 6, if lcross Q (.inr (.inl t)) then 1 else 0) ≤ 4 := by
    simp only [Fin.sum_univ_six, lcross, lends, triE]
    by_cases h0 : Q (.K 0) <;> by_cases h1 : Q (.K 1) <;> by_cases h2 : Q (.K 2) <;>
      by_cases h3 : Q (.K 3) <;> by_cases h4 : Q (.K 4) <;> by_cases h5 : Q (.K 5) <;>
      simp [h0, h1, h2, h3, h4, h5]
  have h3 : (∑ a : Fin 6, if lcross Q (.inr (.inr (.inl a))) then 1 else 0) +
      (∑ a : Fin 6, if lcross Q (.inr (.inr (.inr (.inl a)))) then 1 else 0) = 6 := by
    rw [← Finset.sum_add_distrib]
    have : ∀ a : Fin 6, ((if lcross Q (.inr (.inr (.inl a))) then 1 else 0) +
        (if lcross Q (.inr (.inr (.inr (.inl a)))) then 1 else 0) : ℕ) = 1 := by
      intro a
      simp only [lcross, lends]
      by_cases hk : Q (.K (aIdx a)) <;> by_cases hu : Q .U <;> simp_all
    simp [this]
  have h4 : (∑ u : Unit, if lcross Q (.inr (.inr (.inr (.inr u)))) then 1 else 0) ≤ 1 := by
    simp only [Finset.univ_unique, Finset.sum_singleton]
    split_ifs <;> simp
  omega

/-! ### The sets used in the argument -/

/-- The twelve vertices of gadget `i`. -/
private def KS (i : Fin 13) : Finset CVert := Finset.univ.image fun a : Fin 12 => some (i, some a)

private def isKb : LV → Bool
  | .K _ => true
  | _ => false

private theorem cut_KS (i : Fin 13) : cutSize cexGraph (KS i) = 12 := by
  rw [cexGraph_cut]
  have hQ : ∀ i' l, shift i' l ∈ KS i ↔ (i' = i ∧ isKb l = true) := by
    intro i' l
    cases l <;> simp [KS, shift, isKb, eq_comm]
  have h12 : (Finset.univ.filter (lcross fun l => isKb l = true)).card = 12 := by decide
  rw [Finset.sum_eq_single i]
  · rw [lcount_congr (Q' := fun l => isKb l = true) (fun l => by rw [hQ i l]; simp), h12]
  · intro i' _ hi'
    exact lcount_false fun l h => hi' ((hQ i' l).mp h).1
  · simp

private theorem sum_KS (s : CVert → ℤ) (i : Fin 13) :
    ∑ v ∈ KS i, s v = ∑ a, s (some (i, some a)) :=
  Finset.sum_image (by intro a _ b _ h; simpa using h)

/-- The vertices `c i` and `c (i + 1)`, gadget `i`, and the vertices `Y1` of gadget `i - 1` and
`Y2` of gadget `i + 1`. -/
private def XS (i : Fin 13) (Y1 Y2 : Finset (Fin 12)) : Finset CVert :=
  insert (some (i, none)) (insert (some (i + 1, none))
    (KS i ∪ (Y1.image (fun a => some (i - 1, some a)) ∪ Y2.image (fun a => some (i + 1, some a)))))

private theorem mem_XS_k {i i' : Fin 13} {a : Fin 12} {Y1 Y2 : Finset (Fin 12)} :
    some (i', some a) ∈ XS i Y1 Y2 ↔ i' = i ∨ (i' = i - 1 ∧ a ∈ Y1) ∨ (i' = i + 1 ∧ a ∈ Y2) := by
  simp only [XS, KS, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_univ,
    true_and, Option.some.injEq, Prod.mk.injEq, reduceCtorEq, and_false, false_or]
  constructor
  · rintro (⟨b, rfl, rfl⟩ | ⟨b, hb, rfl, rfl⟩ | ⟨b, hb, rfl, rfl⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl ⟨rfl, hb⟩)
    · exact Or.inr (Or.inr ⟨rfl, hb⟩)
  · rintro (rfl | ⟨rfl, ha⟩ | ⟨rfl, ha⟩)
    · exact Or.inl ⟨a, rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨a, ha, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨a, ha, rfl, rfl⟩)

private theorem mem_XS_c {i i' : Fin 13} {Y1 Y2 : Finset (Fin 12)} :
    some (i', none) ∈ XS i Y1 Y2 ↔ i' = i ∨ i' = i + 1 := by
  simp [XS, KS]

private theorem mem_XS_w {i : Fin 13} {Y1 Y2 : Finset (Fin 12)} : none ∉ XS i Y1 Y2 := by
  simp [XS, KS]

private theorem cut_XS (i : Fin 13) (Y1 Y2 : Finset (Fin 12)) :
    cutSize cexGraph (XS i Y1 Y2) ≤ 95 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fin13_facts i
  rw [cexGraph_cut]
  have hf : ∀ i', (Finset.univ.filter (lcross fun l => shift i' l ∈ XS i Y1 Y2)).card ≤
      (if i' = i - 1 then 47 else 0) + (if i' = i then 1 else 0) +
        (if i' = i + 1 then 47 else 0) := by
    intro i'
    by_cases h1 : i' = i - 1
    · subst h1
      simp only [ite_true, f2, Ne.symm f3, ite_false, add_zero]
      apply lcount_le
      simp [shift, mem_XS_c, f2, Ne.symm f3, f6]
    by_cases h2 : i' = i
    · subst h2
      simp only [h1, ite_true, Ne.symm f1, ite_false, zero_add, add_zero]
      have h1' : (Finset.univ.filter (lcross fun l => l ≠ LV.W)).card = 1 := by decide
      rw [← h1']
      apply le_of_eq
      apply lcount_congr
      intro l
      cases l <;> simp [shift, mem_XS_k, mem_XS_c, mem_XS_w]
    by_cases h3 : i' = i + 1
    · subst h3
      simp only [h1, h2, ite_true, ite_false, zero_add]
      apply lcount_le
      simp [shift, mem_XS_c, f4, f5]
    · simp only [h1, h2, h3, ite_false, add_zero, nonpos_iff_eq_zero]
      apply lcount_false
      intro l
      cases l with
      | K a => simp [shift, mem_XS_k, h1, h2, h3]
      | U => simp [shift, mem_XS_c, h2, h3]
      | Vt =>
        simp only [shift, mem_XS_c, not_or]
        refine ⟨fun h => h1 (eq_sub_of_add_eq h), fun h => h2 (add_right_cancel h)⟩
      | W => exact mem_XS_w
  calc _ ≤ ∑ i' : Fin 13, ((if i' = i - 1 then 47 else 0) + (if i' = i then 1 else 0) +
        (if i' = i + 1 then 47 else 0)) := Finset.sum_le_sum fun i' _ => hf i'
    _ = 95 := by simp [Finset.sum_add_distrib]

private theorem sum_XS (s : CVert → ℤ) (i : Fin 13) (Y1 Y2 : Finset (Fin 12)) :
    ∑ v ∈ XS i Y1 Y2, s v = s (some (i, none)) + s (some (i + 1, none)) +
      ∑ a, s (some (i, some a)) + ∑ a ∈ Y1, s (some (i - 1, some a)) +
        ∑ a ∈ Y2, s (some (i + 1, some a)) := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := fin13_facts i
  rw [XS, Finset.sum_insert (by simp [KS, Ne.symm f1]), Finset.sum_insert (by simp [KS]),
    Finset.sum_union (by
      rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [KS, Finset.mem_image, Finset.mem_univ, true_and] at hv
      obtain ⟨a, rfl⟩ := hv
      simp [f1] at hv'),
    Finset.sum_union (by
      rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [Finset.mem_image] at hv hv'
      obtain ⟨a, _, rfl⟩ := hv
      obtain ⟨b, _, hb⟩ := hv'
      simp [f3] at hb),
    sum_KS, Finset.sum_image (by intro a _ b _ h; simpa using h),
    Finset.sum_image (by intro a _ b _ h; simpa using h)]
  ring

/-- Twelve signs adding up to `0` contain six copies of each sign. -/
private theorem half_sum (f : Fin 12 → ℤ) (σ : ℤ) (hf : ∀ a, f a = 1 ∨ f a = -1)
    (hσ : σ = 1 ∨ σ = -1) (h0 : ∑ a, f a = 0) :
    ∑ a ∈ Finset.univ.filter (fun a => f a = σ), f a = 6 * σ := by
  have hA : ∑ a ∈ Finset.univ.filter (fun a => f a = σ), f a =
      (Finset.univ.filter (fun a => f a = σ)).card * σ := by
    rw [Finset.sum_congr rfl (fun a ha => (Finset.mem_filter.mp ha).2)]
    simp
  have hB : ∑ a ∈ Finset.univ.filter (fun a => ¬ f a = σ), f a =
      (Finset.univ.filter (fun a => ¬ f a = σ)).card * (-σ) := by
    rw [Finset.sum_congr rfl (fun a ha => (show f a = -σ by
      have := (Finset.mem_filter.mp ha).2
      rcases hf a with h | h <;> rcases hσ with h' | h' <;> omega))]
    simp
  have hc := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun a => f a = σ)
  have hs := Finset.sum_filter_add_sum_filter_not Finset.univ (fun a => f a = σ) f
  rw [h0, hA, hB] at hs
  rw [hA]
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  rcases hσ with rfl | rfl
  · push_cast at hs ⊢; omega
  · push_cast at hs ⊢; omega

private theorem cutSize_singleton {V E : Type} (M : EdgeIndexedMultigraph V E) (v : V) :
    cutSize M ↑({v} : Finset V) = M.degree v := by
  rw [Finset.coe_singleton, cutSize, EdgeIndexedMultigraph.degree]
  congr 1
  ext e
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, EdgeIndexedMultigraph.inc_iff]
  constructor
  · rintro ⟨u, hu, w, _, rfl, _⟩
    exact hu
  · intro hv
    induction hab : M.ends e using Sym2.inductionOn with
    | _ a b =>
      have hab' : a ≠ b := by
        rintro rfl
        exact M.loopless e a hab
      rw [hab] at hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨v, Sym2.mem_mk_left _ _, b, Sym2.mem_mk_right _ _, rfl, Ne.symm hab'⟩
      · exact ⟨v, Sym2.mem_mk_right _ _, a, Sym2.mem_mk_left _ _, rfl, hab'⟩

/-- The graph has no nowhere-zero `r`-flow for `r < 7/3 + 1/1000`. -/
private theorem cexGraph_noFlow {r : ℝ} (hr : r < 7 / 3 + 1 / 1000) :
    ¬ HasNowhereZeroFlow cexGraph r := by
  intro hflow
  obtain ⟨s, hs⟩ := flow_ineq cexGraph hr hflow
  have h1 : ∀ v, s v = 1 ∨ s v = -1 := by
    intro v
    have hc : cutSize cexGraph ↑({v} : Finset CVert) = 13 := by
      rw [cutSize_singleton]
      exact cexGraph_isRGraph.1 v
    obtain ⟨h7, hev⟩ := hs {v} (by rw [hc]; norm_num)
    rw [Finset.sum_singleton, hc] at h7 hev
    obtain ⟨m, hm⟩ := hev
    have := le_abs_self (s v)
    have := neg_abs_le (s v)
    push_cast at h7 hm
    omega
  have h2 : ∀ i, ∑ a, s (some (i, some a)) = 0 := by
    intro i
    obtain ⟨h7, hev⟩ := hs (KS i) (by rw [cut_KS]; norm_num)
    rw [sum_KS, cut_KS] at h7 hev
    obtain ⟨m, hm⟩ := hev
    have := le_abs_self (∑ a, s (some (i, some a)))
    have := neg_abs_le (∑ a, s (some (i, some a)))
    push_cast at h7 hm
    omega
  have h3 : ∀ i : Fin 13, s (some (i + 1, none)) = - s (some (i, none)) := by
    intro i
    by_contra hne
    have hσ : s (some (i + 1, none)) = s (some (i, none)) := by
      rcases h1 (some (i, none)) with h | h <;> rcases h1 (some (i + 1, none)) with h' | h' <;>
        omega
    have hY1 := half_sum (fun a => s (some (i - 1, some a))) (s (some (i, none)))
      (fun a => h1 _) (h1 _) (h2 (i - 1))
    have hY2 := half_sum (fun a => s (some (i + 1, some a))) (s (some (i, none)))
      (fun a => h1 _) (h1 _) (h2 (i + 1))
    set Y1 := Finset.univ.filter fun a => s (some (i - 1, some a)) = s (some (i, none))
    set Y2 := Finset.univ.filter fun a => s (some (i + 1, some a)) = s (some (i, none))
    have hcut := cut_XS i Y1 Y2
    obtain ⟨h7, _⟩ := hs (XS i Y1 Y2) (by omega)
    rw [sum_XS, h2 i, hY1, hY2, hσ] at h7
    have := le_abs_self (s (some (i, none)) + s (some (i, none)) + 0 + 6 * s (some (i, none)) +
      6 * s (some (i, none)))
    have := neg_abs_le (s (some (i, none)) + s (some (i, none)) + 0 + 6 * s (some (i, none)) +
      6 * s (some (i, none)))
    rcases h1 (some (i, none)) with h | h <;> omega
  have hsum : ∑ i : Fin 13, s (some (i + 1, none)) = ∑ i : Fin 13, s (some (i, none)) :=
    Equiv.sum_comp (Equiv.addRight (1 : Fin 13)) (fun i => s (some (i, none)))
  rw [Finset.sum_congr rfl (fun i _ => h3 i), Finset.sum_neg_distrib] at hsum
  have h0 : ∑ i : Fin 13, s (some (i, none)) = 0 := by linarith
  have hev : Even (∑ i : Fin 13, (s (some (i, none)) + 1)) :=
    Finset.sum_induction _ Even (fun _ _ => Even.add) ⟨0, rfl⟩ fun i _ => by
      rcases h1 (some (i, none)) with h | h <;> rw [h] <;> decide
  rw [Finset.sum_add_distrib, h0] at hev
  norm_num at hev
  obtain ⟨m, hm⟩ := hev
  omega

/--
Resolved false: Mattiolo and Steffen construct, for every odd `p ≥ 3` and `t = 2p`, a `(2t +
1)`-regular class 1 graph (with parallel edges) of circular flow number greater than `2 + 2/t`;
class 1 regular graphs are `(2t + 1)`-graphs, and the paper states that this disproves the
conjecture for `(2t + 1)`-graphs. Source: Open Problem Garden, Circular flow numbers of r-graphs
(node 59997; E. Steffen), http://www.openproblemgarden.org/op/circular_flow_numbers_of_r_graphs;
resolution: D. Mattiolo and E. Steffen, Edge colorings and circular flows on regular graphs, J.
Graph Theory 99 (2022), 399-413, doi:10.1002/jgt.22746; arXiv:2001.02484, Section 1: Conjecture 1.5
([11], Steffen): 'Let G be a (2t+1)-graph. Then φ_c(G) ≤ 2 + 2/t'; 'Since (2t+1)-regular class 1
graphs are (2t+1)-graphs Conjecture 1.5 implies Conjecture 1.4. We show that both these conjectures
are false'; Corollary 3.5: for every odd p ≥ 3 and k = 2p there is a (2k+1)-regular class 1 graph G
with φ_c(G) > 2 + 2/k (graphs may have multiple edges), https://doi.org/10.1002/jgt.22746.
-/
public theorem circularFlowOddRegularGraphs_refuted : ¬ circularFlowOddRegularGraphs := by
  intro h
  obtain ⟨hne, hle⟩ := h 6 (by norm_num) CVert CEdge cexGraph cexGraph_isRGraph
  have hlow : 7 / 3 + 1 / 1000 ≤ sInf {r : ℝ | HasNowhereZeroFlow cexGraph r} := by
    refine le_csInf hne fun r hr => ?_
    by_contra hlt
    exact cexGraph_noFlow (lt_of_not_ge hlt) hr
  norm_num at hle
  linarith

end MathlibExt.GraphTheory.CircularFlowOddRegularGraphsOpenGardenProblem59997Wanted
