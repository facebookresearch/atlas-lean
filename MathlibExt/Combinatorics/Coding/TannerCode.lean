/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Density
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Mul
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Pi

import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Tanner codes

A `RegularIncidence ι V d` attaches to every vertex `v : V` an injective labelling `port v` of
`d` coordinates in `ι`, such that every coordinate is attached to exactly two vertices: the
edges of a `d`-regular graph, as coordinates, are the motivating example
(`RegularIncidence.ofSimpleGraph`). For a binary code `C₀ ⊆ 𝔽₂^d`, the Tanner code (expander
code) `T.code C₀` consists of the words whose local view `x ∘ port v` at every vertex lies in
`C₀`.

The incidence structure *expands* with parameter `μ` (`RegularIncidence.Expands`) if every set
`S` of coordinates all of whose ends lie in a vertex set `R` satisfies
`2 |S| ≤ d |R|² / |V| + μ |R|`; for the edges of a graph this follows from a bound on the number
of edges inside `R` (`RegularIncidence.expands_ofSimpleGraph`).

* `RegularIncidence.finrank_code`: `dim T.code C₀ ≥ |ι| - |V| (d - dim C₀)`.
* `RegularIncidence.liftCheck`: a check of `C₀` at a vertex, as a check of `T.code C₀`.
* `RegularIncidence.exists_closure`: in an expanding incidence structure, a small vertex set has a
  closure at most twice as large outside which every vertex has few coordinates touching it.
* `RegularIncidence.ofSimpleGraph`, `RegularIncidence.expands_ofSimpleGraph`: the incidence
  structure of a regular graph, and its expansion under an edge-count bound.

`CSLibExt` has another expander code, `Cslib.CodingTheory.expanderCode`
(`CSLibExt/Coding/ExpanderCodeDistance.lean`), with a different encoding: bits on the left vertices
of a bipartite graph and parity checks on the right. A `MathlibExt` module cannot import it.

## References

* R. M. Tanner, *A recursive approach to low complexity codes*, IEEE Trans. Inform. Theory 27
  (1981), 533–547.
* M. Sipser and D. A. Spielman, *Expander codes*, IEEE Trans. Inform. Theory 42 (1996),
  1710–1722.
* I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Good locally testable codes*,
  arXiv:2207.11929, Section 3.1.
-/

namespace MathlibExt.Combinatorics.Coding.TannerCode

open Finset

/-- **Regular incidence structure.** Every vertex `v : V` carries an injective labelling
`port v : Fin d → ι` of `d` coordinates, and every coordinate is attached to exactly two
vertices: the edge–vertex incidence of a loopless `d`-regular multigraph with edge set `ι` whose
edges at each vertex are numbered. -/
structure RegularIncidence (ι V : Type*) [Fintype ι] [DecidableEq ι] [Fintype V] (d : ℕ) where
  /-- The coordinate at each label of each vertex. -/
  port : V → Fin d → ι
  port_injective : ∀ v, Function.Injective (port v)
  card_ends : ∀ e, (univ.filter fun v => ∃ t, port v t = e).card = 2

namespace RegularIncidence

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] {d : ℕ}
  (T : RegularIncidence ι V d)

/-- The coordinates attached to the vertex `v`. -/
def inc (v : V) : Finset ι := univ.image (T.port v)

theorem mem_inc {v : V} {e : ι} : e ∈ T.inc v ↔ ∃ t, T.port v t = e := by
  simp [inc]

theorem card_inc (v : V) : (T.inc v).card = d := by
  rw [inc, card_image_of_injective _ (T.port_injective v), card_univ, Fintype.card_fin]

/-- The two vertices to which the coordinate `e` is attached. -/
def ends (e : ι) : Finset V := univ.filter fun v => e ∈ T.inc v

theorem mem_ends {e : ι} {v : V} : v ∈ T.ends e ↔ e ∈ T.inc v := by simp [ends]

theorem card_ends_eq (e : ι) : (T.ends e).card = 2 := by
  have := T.card_ends e
  simp only [ends, mem_inc]
  exact this

theorem exists_mem_inc (e : ι) : ∃ v, e ∈ T.inc v := by
  have h := T.card_ends_eq e
  obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < (T.ends e).card)
  exact ⟨v, T.mem_ends.mp hv⟩

/-- A coordinate attached to two distinct vertices `u` and `v` is attached to no other
vertex. -/
theorem eq_or_eq_of_mem_inc {e : ι} {u v w : V} (hu : e ∈ T.inc u)
    (hv : e ∈ T.inc v) (huv : u ≠ v) (hw : e ∈ T.inc w) : w = u ∨ w = v := by
  classical
  by_contra h
  push Not at h
  have hsub : ({u, v, w} : Finset V) ⊆ T.ends e := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> simp [mem_ends, *]
  have := card_le_card hsub
  rw [T.card_ends_eq, card_insert_of_notMem (by simp [huv, h.1.symm]),
    card_insert_of_notMem (by simp [h.2.symm]), card_singleton] at this
  omega

/-- **Double counting.** Every set `S` of coordinates satisfies
`∑ v, |inc v ∩ S| = 2 |S|`. -/
theorem sum_card_inc_inter (S : Finset ι) : ∑ v, (T.inc v ∩ S).card = 2 * S.card := by
  have h1 : ∑ v, (T.inc v ∩ S).card = ∑ v, ∑ e ∈ S, if e ∈ T.inc v then 1 else 0 := by
    refine sum_congr rfl fun v _ => ?_
    rw [sum_boole, inter_comm, filter_mem_eq_inter]
    simp
  rw [h1, sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_boole]
  simpa [ends] using T.card_ends_eq e

include T in
/-- The number of coordinates is half the number of incidences: `2 |ι| = d |V|`. -/
theorem two_mul_card : 2 * Fintype.card ι = d * Fintype.card V := by
  have := T.sum_card_inc_inter univ
  simp only [inter_univ, card_inc, sum_const, card_univ, smul_eq_mul] at this
  rw [← this, mul_comm]

/-- **Tanner code.** The words `x : ι → 𝔽₂` whose local view `x ∘ port v` lies in `C₀` at
every vertex `v`. -/
def code (C₀ : Submodule (ZMod 2) (Fin d → ZMod 2)) : Submodule (ZMod 2) (ι → ZMod 2) where
  carrier := {x | ∀ v, x ∘ T.port v ∈ C₀}
  zero_mem' := fun _ => C₀.zero_mem
  add_mem' := fun hx hy v => C₀.add_mem (hx v) (hy v)
  smul_mem' := fun c _ hx v => C₀.smul_mem c (hx v)

theorem mem_code {C₀ : Submodule (ZMod 2) (Fin d → ZMod 2)} {x : ι → ZMod 2} :
    x ∈ T.code C₀ ↔ ∀ v, x ∘ T.port v ∈ C₀ := Iff.rfl

/-- **Rate of a Tanner code**: `dim T.code C₀ ≥ |ι| - |V| (d - dim C₀)`. This is the rate half of
Proposition 3.1 of Dinur, Evra, Livne, Lubotzky and Mozes (after Sipser and Spielman), stated
there for Cayley graphs and generalized here to every regular incidence structure. -/
theorem finrank_code (C₀ : Submodule (ZMod 2) (Fin d → ZMod 2)) :
    (Fintype.card ι : ℝ) - Fintype.card V * (d - Module.finrank (ZMod 2) C₀) ≤
      Module.finrank (ZMod 2) (T.code C₀) := by
  classical
  let Φ : (ι → ZMod 2) →ₗ[ZMod 2] (V → (Fin d → ZMod 2) ⧸ C₀) :=
    LinearMap.pi fun v => C₀.mkQ ∘ₗ LinearMap.funLeft (ZMod 2) (ZMod 2) (T.port v)
  have hker : LinearMap.ker Φ = T.code C₀ := by
    ext x
    simp [Φ, mem_code, LinearMap.pi_apply, funext_iff, Submodule.Quotient.mk_eq_zero,
      LinearMap.funLeft]
  have h1 := LinearMap.finrank_range_add_finrank_ker Φ
  have h2 : Module.finrank (ZMod 2) (LinearMap.range Φ) ≤
      Fintype.card V * (d - Module.finrank (ZMod 2) C₀) := by
    refine (Submodule.finrank_le _).trans (le_of_eq ?_)
    rw [Module.finrank_pi_fintype, sum_const, card_univ, smul_eq_mul]
    congr 1
    have := Submodule.finrank_quotient_add_finrank C₀
    rw [Module.finrank_fin_fun] at this
    omega
  rw [hker, Module.finrank_fintype_fun_eq_card] at h1
  have hC : Module.finrank (ZMod 2) C₀ ≤ d := by
    have := Submodule.finrank_le C₀
    rwa [Module.finrank_fin_fun] at this
  have h2' : (Module.finrank (ZMod 2) (LinearMap.range Φ) : ℝ) ≤
      Fintype.card V * (d - Module.finrank (ZMod 2) C₀) := by
    have := (Nat.cast_le (α := ℝ)).mpr h2
    rwa [Nat.cast_mul, Nat.cast_sub hC] at this
  have h1' : (Module.finrank (ZMod 2) (LinearMap.range Φ) : ℝ) +
      Module.finrank (ZMod 2) (T.code C₀) = Fintype.card ι := by exact_mod_cast h1
  linarith

/-- The check `∑ t, a t • e_{port v t}` supported on the coordinates attached to `v`. -/
def liftCheck (v : V) (a : Fin d → ZMod 2) : ι → ZMod 2 :=
  ∑ t, a t • Pi.single (T.port v t) 1

theorem dotProduct_liftCheck (y : ι → ZMod 2) (v : V) (a : Fin d → ZMod 2) :
    y ⬝ᵥ T.liftCheck v a = (y ∘ T.port v) ⬝ᵥ a := by
  rw [liftCheck, dotProduct_sum]
  simp only [dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
  rw [dotProduct]
  exact sum_congr rfl fun t _ => mul_comm _ _

theorem liftCheck_apply_eq_zero {v : V} (a : Fin d → ZMod 2) {e : ι} (he : e ∉ T.inc v) :
    T.liftCheck v a e = 0 := by
  rw [liftCheck, Finset.sum_apply]
  refine sum_eq_zero fun t _ => ?_
  have : T.port v t ≠ e := fun h => he (T.mem_inc.mpr ⟨t, h⟩)
  simp [this.symm]

theorem hammingNorm_liftCheck_le (v : V) (a : Fin d → ZMod 2) :
    hammingNorm (T.liftCheck v a) ≤ d := by
  unfold hammingNorm
  calc (univ.filter fun e => T.liftCheck v a e ≠ 0).card ≤ (T.inc v).card :=
        card_le_card fun e he => by
          by_contra h
          exact (mem_filter.mp he).2 (T.liftCheck_apply_eq_zero a h)
    _ = d := T.card_inc v

/-- The coordinates all of whose ends lie in `U`. -/
def interior [DecidableEq V] (U : Finset V) : Finset ι :=
  univ.filter fun e => ∀ v, e ∈ T.inc v → v ∈ U

/-- The coordinates with an end in `U`. -/
def touching (U : Finset V) : Finset ι := univ.filter fun e => ∃ u ∈ U, e ∈ T.inc u

/-- **Expansion.** Every set `S` of coordinates all of whose ends lie in a vertex set `R`
satisfies `2 |S| ≤ d |R|² / |V| + μ |R|`. -/
def Expands (μ : ℝ) : Prop :=
  ∀ (S : Finset ι) (R : Finset V), (∀ e ∈ S, ∀ v, e ∈ T.inc v → v ∈ R) →
    2 * (S.card : ℝ) ≤ d * R.card ^ 2 / Fintype.card V + μ * R.card

theorem card_touching_le (U : Finset V) : (T.touching U).card ≤ d * U.card := by
  classical
  have : T.touching U ⊆ U.biUnion T.inc := fun e he => by
    obtain ⟨u, hu, heu⟩ := (mem_filter.mp he).2
    exact mem_biUnion.mpr ⟨u, hu, heu⟩
  refine (card_le_card this).trans (card_biUnion_le.trans (le_of_eq ?_))
  rw [sum_congr rfl fun u _ => T.card_inc u, sum_const, smul_eq_mul, mul_comm]

/-- Adding a vertex `v ∉ U` to `U` adds to the interior at least the coordinates attached to `v`
that touch `U`. -/
theorem card_interior_add_le [DecidableEq V] {U : Finset V} {v : V} (hv : v ∉ U) :
    (T.interior U).card + (T.inc v ∩ T.touching U).card ≤
      (T.interior (insert v U)).card := by
  rw [← card_union_of_disjoint]
  · refine card_le_card fun e he => ?_
    simp only [interior, touching, mem_union, mem_filter, mem_univ, true_and, mem_inter] at he ⊢
    intro w hw
    rcases he with he | ⟨hev, u, hu, heu⟩
    · exact mem_insert_of_mem (he w hw)
    · rcases T.eq_or_eq_of_mem_inc hev heu (fun h => hv (h ▸ hu)) hw with rfl | rfl
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem hu
  · rw [disjoint_left]
    intro e he he'
    exact hv ((mem_filter.mp he).2 v (mem_inter.mp he').1)

/-- **Closure of a small vertex set.** Let `T` expand with parameter `μ`, let `θ > 0`, `d > 0`,
and let `U₀` satisfy `2 d |U₀| / |V| + μ < θ d`. Then there is `U ⊇ U₀` with `|U| ≤ 2 |U₀|`
such that every vertex outside `U` has fewer than `θ d` attached coordinates touching `U`.

This is the iterative closure of the proof of Lemma 3.11 of Dinur, Evra, Livne, Lubotzky and
Mozes (arXiv:2207.11929), taken here as a maximal set instead of an iteration. -/
theorem exists_closure {μ : ℝ} (hE : T.Expands μ) {θ : ℝ} (hθ : 0 < θ)
    (hd : 0 < d) (U₀ : Finset V) (hsmall : 2 * d * U₀.card / Fintype.card V + μ < θ * d) :
    ∃ U, U₀ ⊆ U ∧ U.card ≤ 2 * U₀.card ∧
      ∀ v ∉ U, ((T.inc v ∩ T.touching U).card : ℝ) < θ * d := by
  classical
  set P : Finset V → Prop := fun U => U₀ ⊆ U ∧ U.card ≤ 2 * U₀.card ∧
    θ * d * ((U.card : ℝ) - U₀.card) ≤ (T.interior U).card with hP
  obtain ⟨U, hU, hmax⟩ := exists_max_image (univ.filter P) card
    ⟨U₀, by simp [hP]; omega⟩
  simp only [mem_filter, mem_univ, true_and, hP] at hU hmax
  obtain ⟨hU₀, hUc, hUi⟩ := hU
  refine ⟨U, hU₀, hUc, fun v hv => ?_⟩
  by_contra hcon
  push Not at hcon
  have hins := T.card_interior_add_le hv
  have hU'i : θ * d * (((insert v U).card : ℝ) - U₀.card) ≤
      (T.interior (insert v U)).card := by
    rw [card_insert_of_notMem hv]
    have : ((T.interior U).card : ℝ) + (T.inc v ∩ T.touching U).card ≤
        (T.interior (insert v U)).card := by exact_mod_cast hins
    push_cast
    nlinarith
  by_cases hle : (insert v U).card ≤ 2 * U₀.card
  · have := hmax (insert v U) ⟨hU₀.trans (subset_insert _ _), hle, hU'i⟩
    rw [card_insert_of_notMem hv] at this
    omega
  · -- `U` already has `2 |U₀|` vertices, which expansion forbids
    have hUeq : U.card = 2 * U₀.card := by
      rw [card_insert_of_notMem hv] at hle; omega
    have hd : (0 : ℝ) < d := by exact_mod_cast hd
    have hpos : 0 < (T.inc v ∩ T.touching U).card := by
      have : (0 : ℝ) < (T.inc v ∩ T.touching U).card := lt_of_lt_of_le (by positivity) hcon
      exact_mod_cast this
    obtain ⟨e, he⟩ := card_pos.mp hpos
    obtain ⟨u, hu, -⟩ := (mem_filter.mp (mem_inter.mp he).2).2
    have hU₀pos : (0 : ℝ) < U₀.card := by
      have : 0 < U.card := card_pos.mpr ⟨u, hu⟩
      exact_mod_cast (by omega : 0 < U₀.card)
    have hexp := hE (T.interior U) U fun e he w hw => (mem_filter.mp he).2 w hw
    rw [hUeq] at hUi hexp
    push_cast at hUi hexp
    have h2 : 2 * (U₀.card : ℝ) * (θ * d) ≤
        2 * U₀.card * (2 * d * U₀.card / Fintype.card V + μ) := by
      have : 2 * d * (U₀.card : ℝ) / Fintype.card V * (2 * U₀.card) =
          d * (2 * U₀.card) ^ 2 / Fintype.card V := by ring
      nlinarith
    have := le_of_mul_le_mul_left h2 (by positivity)
    linarith

/-- The number of coordinates attached to `v` on which `x` is nonzero is the Hamming weight of
the local view `x ∘ port v`. -/
theorem card_filter_inc_ne_zero (x : ι → ZMod 2) (v : V) :
    ((T.inc v).filter fun e => x e ≠ 0).card = hammingNorm (x ∘ T.port v) := by
  rw [inc, filter_image, card_image_of_injective _ (T.port_injective v)]
  rfl

end RegularIncidence

end MathlibExt.Combinatorics.Coding.TannerCode

namespace SimpleGraph

open Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

namespace IsRegularOfDegree

variable (hreg : G.IsRegularOfDegree d)

/-- The `t`-th neighbor of `v` in a `d`-regular graph, for a fixed numbering of the neighbors of
each vertex. -/
noncomputable def neighbor (v : V) (t : Fin d) : V :=
  ((Finset.equivFinOfCardEq (hreg v)).symm t : V)

/-- The `t`-th neighbor of `v` is adjacent to `v`. -/
theorem adj_neighbor (v : V) (t : Fin d) : G.Adj v (hreg.neighbor v t) :=
  (G.mem_neighborFinset v _).mp ((Finset.equivFinOfCardEq (hreg v)).symm t).2

theorem neighbor_injective (v : V) : Function.Injective (hreg.neighbor v) := fun _ _ h =>
  (Finset.equivFinOfCardEq (hreg v)).symm.injective (Subtype.ext h)

theorem exists_neighbor_eq {v w : V} (h : G.Adj v w) : ∃ t, hreg.neighbor v t = w :=
  ⟨Finset.equivFinOfCardEq (hreg v) ⟨w, (G.mem_neighborFinset v w).mpr h⟩, by simp [neighbor]⟩

/-- The edge from `v` to its `t`-th neighbor, as an element of the edge finset. -/
noncomputable def incidentEdge (v : V) (t : Fin d) : G.edgeFinset :=
  ⟨s(v, hreg.neighbor v t), G.mem_edgeFinset.mpr (hreg.adj_neighbor v t)⟩

/-- Some label of `v` gives the edge `e` exactly when `v` is an endpoint of `e`. -/
theorem exists_incidentEdge_eq_iff (v : V) (e : G.edgeFinset) :
    (∃ t, hreg.incidentEdge v t = e) ↔ v ∈ (e : Sym2 V) := by
  constructor
  · rintro ⟨t, rfl⟩
    exact Sym2.mem_mk_left _ _
  · intro hv
    obtain ⟨w, hw⟩ := hv
    have hadj : G.Adj v w := by
      have := G.mem_edgeFinset.mp e.2
      rwa [hw, G.mem_edgeSet] at this
    obtain ⟨t, ht⟩ := hreg.exists_neighbor_eq hadj
    exact ⟨t, Subtype.ext (by simp [incidentEdge, ht, hw])⟩

end IsRegularOfDegree

omit [Fintype V] in
variable (G) in
/-- The number of ordered pairs of adjacent vertices of `R` is `∑ v ∈ R, #{w ∈ R | v ~ w}`. -/
theorem card_interedges_self_eq_sum (R : Finset V) :
    (G.interedges R R).card = ∑ v ∈ R, (R.filter (G.Adj v)).card := by
  rw [SimpleGraph.interedges, Rel.interedges, card_filter, sum_product]
  exact sum_congr rfl fun v _ => (card_filter _ _).symm

end SimpleGraph

namespace MathlibExt.Combinatorics.Coding.TannerCode

open Finset

namespace RegularIncidence

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
  (hreg : G.IsRegularOfDegree d)

/-- **The incidence structure of a regular graph.** Coordinates are the edges, numbered
`0, …, |E| - 1`; the labels of a vertex are its neighbors. -/
noncomputable def ofSimpleGraph : RegularIncidence (Fin G.edgeFinset.card) V d where
  port v t := G.edgeFinset.equivFin (hreg.incidentEdge v t)
  port_injective v t t' h := by
    have h' := congrArg Subtype.val (G.edgeFinset.equivFin.injective h)
    exact hreg.neighbor_injective v (Sym2.congr_right.mp h')
  card_ends i := by
    classical
    have hiff : ∀ v, (∃ t, G.edgeFinset.equivFin (hreg.incidentEdge v t) = i) ↔
        v ∈ ((G.edgeFinset.equivFin.symm i : G.edgeFinset) : Sym2 V) := fun v => by
      rw [← hreg.exists_incidentEdge_eq_iff]
      exact exists_congr fun t => (Equiv.eq_symm_apply _).symm
    change (univ.filter fun v => ∃ t, G.edgeFinset.equivFin (hreg.incidentEdge v t) = i).card = 2
    rw [filter_congr fun v _ => hiff v]
    have he := G.mem_edgeFinset.mp (G.edgeFinset.equivFin.symm i).2
    generalize ((G.edgeFinset.equivFin.symm i : G.edgeFinset) : Sym2 V) = e at he ⊢
    induction e using Sym2.ind with
    | h a b =>
      have hab : a ≠ b := G.ne_of_adj (G.mem_edgeSet.mp he)
      have : (univ.filter fun v => v ∈ s(a, b)) = {a, b} := by
        ext v; simp [Sym2.mem_iff]
      rw [this, card_pair hab]

/-- The edge numbered `i` is attached to `v` exactly when `v` is an endpoint of it. -/
theorem mem_inc_ofSimpleGraph {v : V} {i : Fin G.edgeFinset.card} :
    i ∈ (ofSimpleGraph G hreg).inc v ↔
      v ∈ ((G.edgeFinset.equivFin.symm i : G.edgeFinset) : Sym2 V) := by
  rw [mem_inc, ← hreg.exists_incidentEdge_eq_iff]
  exact exists_congr fun t => (Equiv.eq_symm_apply _).symm

/-- **Edges of a graph with a mixing bound expand.** Let `G` be `d`-regular, and let every vertex
set `R` span at most `d |R|² / |V| + μ |R|` ordered pairs of adjacent vertices. Then the
incidence structure of `G` expands with parameter `μ`. -/
theorem expands_ofSimpleGraph {μ : ℝ}
    (hmix : ∀ R : Finset V,
      ((G.interedges R R).card : ℝ) ≤ d * R.card ^ 2 / Fintype.card V + μ * R.card) :
    (ofSimpleGraph G hreg).Expands μ := by
  classical
  intro S R hSR
  set T := ofSimpleGraph G hreg
  have hA : ∑ v, (T.inc v ∩ S).card = ∑ v ∈ R, (T.inc v ∩ S).card := by
    refine (sum_subset (subset_univ R) fun v _ hv => ?_).symm
    refine card_eq_zero.mpr (eq_empty_of_forall_notMem fun e he => hv ?_)
    exact hSR e (mem_inter.mp he).2 v (mem_inter.mp he).1
  have hB : ∀ v ∈ R, (T.inc v ∩ S).card ≤ (R.filter (G.Adj v)).card := by
    intro v _
    have h1 : T.inc v ∩ S ⊆ (univ.filter fun t => T.port v t ∈ S).image (T.port v) := by
      intro e he
      obtain ⟨t, rfl⟩ := T.mem_inc.mp (mem_inter.mp he).1
      exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, (mem_inter.mp he).2⟩)
    refine (card_le_card h1).trans (card_image_le.trans ?_)
    refine card_le_card_of_injOn (hreg.neighbor v) (fun t ht => ?_)
      (fun t _ t' _ h => hreg.neighbor_injective v h)
    have htS := (mem_filter.mp ht).2
    refine mem_filter.mpr ⟨hSR _ htS _ ?_, hreg.adj_neighbor v t⟩
    rw [mem_inc_ofSimpleGraph]
    have : G.edgeFinset.equivFin.symm (T.port v t) = hreg.incidentEdge v t :=
      Equiv.symm_apply_apply _ _
    rw [this]
    exact Sym2.mem_mk_right _ _
  have h2 : 2 * S.card ≤ (G.interedges R R).card := by
    rw [← T.sum_card_inc_inter S, hA, G.card_interedges_self_eq_sum]
    exact sum_le_sum hB
  calc 2 * (S.card : ℝ) ≤ (G.interedges R R).card := by exact_mod_cast h2
    _ ≤ _ := hmix R

end RegularIncidence

end MathlibExt.Combinatorics.Coding.TannerCode

end
