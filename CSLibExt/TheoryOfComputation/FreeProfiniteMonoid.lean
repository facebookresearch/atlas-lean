/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.Congruences.ProfiniteDistance
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import Mathlib.Topology.UniformSpace.Cauchy
public import Mathlib.Topology.UniformSpace.Completion
public import Mathlib.Topology.UniformSpace.Defs

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Group.Ext
import Mathlib.Data.Set.Finite.List
import Mathlib.Topology.UniformSpace.OfCompactT2

/-!
# The profinite metric and the free profinite monoid

Let `A` be a finite alphabet. A finite monoid separates two words over `A` when some morphism
from `A^*` onto it takes different values on them (`Cslib.Language.Separates`). The profinite
distance `d(u, v) = 2 ^ (-r(u, v))` (`Cslib.Language.profiniteDist`), where `r(u, v)` is the
least cardinality of a finite monoid separating `u` and `v`, or `∞` if there is none, is an
ultrametric under which `A^*` is totally bounded; its completion, the profinite words, is
compact, and the product of `A^*` extends continuously to it, giving the free profinite monoid
on `A`.

Source: J.-É. Pin, _Mathematical Foundations of Automata Theory_, lecture notes,
version of March 24, 2025, Section X.2.1 (separation, Proposition X.2.2, the
definitions of `r` and `d`, Propositions X.2.3 and X.2.6), Section X.2.2
(the completion, Theorem X.2.8 and Proposition X.2.9) and Section X.2.3 (the
unique extension of a map on the alphabet, Proposition X.2.11).
-/

@[expose] public section

namespace Cslib.FreeProfiniteMonoidWanted

open Cslib.Language
open UniformSpace (Completion)

private def prefixHom (A : Type*) (n : ℕ) :
    FreeMonoid A →* Function.End {l : List A // l.length ≤ n} where
  toFun u x := ⟨(u.toList ++ x.val).take n, List.length_take_le _ _⟩
  map_one' := by
    funext x
    apply Subtype.ext
    exact List.take_of_length_le x.property
  map_mul' u v := by
    funext x
    apply Subtype.ext
    change ((u.toList ++ v.toList) ++ x.val).take n =
      (u.toList ++ (v.toList ++ x.val).take n).take n
    rw [List.append_assoc]
    conv_rhs => rw [List.take_append, List.take_take]
    rw [Nat.min_eq_left (Nat.sub_le _ _), List.take_append]

private theorem card_mem_of_hom (A M : Type*) [Monoid M] [Fintype M]
    (φ : FreeMonoid A →* M) (u v : FreeMonoid A) (h : φ u ≠ φ v) :
    ∃ n ∈ separatingCards A u v, n ≤ Fintype.card M := by
  classical
  let : Fintype (MonoidHom.mrange φ) := Fintype.ofFinite _
  let e := Fintype.equivFin (MonoidHom.mrange φ)
  let : Monoid (Fin (Fintype.card (MonoidHom.mrange φ))) := e.symm.monoid
  let : Mul (Fin (Fintype.card (MonoidHom.mrange φ))) := e.symm.mul
  let : One (Fin (Fintype.card (MonoidHom.mrange φ))) := e.symm.one
  let ψ := e.symm.mulEquiv.symm.toMonoidHom.comp φ.mrangeRestrict
  refine ⟨Fintype.card (MonoidHom.mrange φ), ⟨inferInstance, ψ, ?_, ?_⟩, ?_⟩
  · exact e.symm.mulEquiv.symm.surjective.comp φ.mrangeRestrict_surjective
  · intro he
    apply h
    exact congrArg Subtype.val (e.symm.mulEquiv.symm.injective he)
  · exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective

private theorem finite_separation (A : Type*) [Finite A]
    (u v : FreeMonoid A) (h : u ≠ v) :
    ∃ (M : Type) (_ : Monoid M) (_ : Fintype M), Separates A M u v := by
  classical
  let n := max u.toList.length v.toList.length
  let B := {l : List A // l.length ≤ n}
  let : Finite B := List.finite_length_le A n
  let : Fintype (Function.End B) := Fintype.ofFinite (B → B)
  have hφ : prefixHom A n u ≠ prefixHom A n v := by
    intro he
    have ht := congrArg (fun f : Function.End B => (f ⟨[], by simp⟩).val) he
    have hu : u.toList.length ≤ n := le_max_left _ _
    have hv : v.toList.length ≤ n := le_max_right _ _
    change (u.toList ++ []).take n = (v.toList ++ []).take n at ht
    simp only [List.append_nil,
      List.take_of_length_le hu, List.take_of_length_le hv] at ht
    exact h (FreeMonoid.ext ht)
  obtain ⟨k, mk, _⟩ := card_mem_of_hom A (Function.End B) (prefixHom A n) u v hφ
  obtain ⟨m, hm⟩ := mk
  exact ⟨Fin k, m, inferInstance, hm⟩

private theorem distance_nonneg (A : Type*) (u v : FreeMonoid A) :
    0 ≤ profiniteDist A u v := by
  unfold profiniteDist
  split
  · exact le_rfl
  · exact pow_nonneg (by norm_num) _

private theorem distance_self (A : Type*) (u : FreeMonoid A) :
    profiniteDist A u u = 0 := by
  have h : separatingCards A u u = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro n ⟨m, φ, _, hφ⟩
    exact hφ rfl
  simp [profiniteDist, h]

private theorem distance_symm (A : Type*) (u v : FreeMonoid A) :
    profiniteDist A u v = profiniteDist A v u := by
  have h : separatingCards A u v = separatingCards A v u := by
    ext n
    constructor <;> rintro ⟨m, φ, hφ, hne⟩
    · exact ⟨m, φ, hφ, hne.symm⟩
    · exact ⟨m, φ, hφ, hne.symm⟩
  simp only [profiniteDist, h]

private theorem distance_card_bound (A : Type*) (u v : FreeMonoid A) (n : ℕ)
    (h : n ∈ separatingCards A u v) : (1 / 2 : ℝ) ^ n ≤ profiniteDist A u v := by
  rw [profiniteDist, ite_eq_right (Set.nonempty_iff_ne_empty.mp ⟨n, h⟩)]
  exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.sInf_le h)

private theorem distance_mono (A : Type*) (u v x y : FreeMonoid A)
    (h : separatingCards A x y ⊆ separatingCards A u v) :
    profiniteDist A x y ≤ profiniteDist A u v := by
  classical
  by_cases he : separatingCards A x y = ∅
  · simpa [profiniteDist, he] using distance_nonneg A u v
  · have hm := Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr he)
    rw [profiniteDist, ite_eq_right he]
    exact distance_card_bound A u v _ (h hm)

private theorem distance_triangle_max (A : Type*) (u v w : FreeMonoid A) :
    profiniteDist A u w ≤ max (profiniteDist A u v) (profiniteDist A v w) := by
  classical
  by_cases he : separatingCards A u w = ∅
  · simpa [profiniteDist, he] using
      (distance_nonneg A u v).trans (le_max_left _ _)
  · obtain ⟨m, φ, hφ, hne⟩ := Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr he)
    rw [profiniteDist, ite_eq_right he]
    by_cases huv : φ u = φ v
    · exact (distance_card_bound A v w _ ⟨m, φ, hφ, by simpa [huv] using hne⟩).trans
        (le_max_right _ _)
    · exact (distance_card_bound A u v _ ⟨m, φ, hφ, huv⟩).trans (le_max_left _ _)

private noncomputable abbrev wordMetric (A : Type*) : PseudoMetricSpace (FreeMonoid A) where
  dist := profiniteDist A
  dist_self := distance_self A
  dist_comm := distance_symm A
  dist_triangle u v w := (distance_triangle_max A u v w).trans
    (max_le_add_of_nonneg (distance_nonneg A u v) (distance_nonneg A v w))

private theorem distance_mul_right (A : Type*) (u v w : FreeMonoid A) :
    profiniteDist A (u * w) (v * w) ≤ profiniteDist A u v := by
  apply distance_mono
  rintro n ⟨m, φ, hφ, hne⟩
  let : Mul (Fin n) := m.toMul
  let : One (Fin n) := m.toOne
  let := m
  refine ⟨m, φ, hφ, ?_⟩
  intro he
  apply hne
  rw [map_mul, map_mul]
  exact congrArg (fun x => x * φ w) he

private theorem distance_mul_left (A : Type*) (u v w : FreeMonoid A) :
    profiniteDist A (w * u) (w * v) ≤ profiniteDist A u v := by
  apply distance_mono
  rintro n ⟨m, φ, hφ, hne⟩
  let : Mul (Fin n) := m.toMul
  let : One (Fin n) := m.toOne
  let := m
  refine ⟨m, φ, hφ, ?_⟩
  intro he
  apply hne
  rw [map_mul, map_mul]
  exact congrArg (fun x => φ w * x) he

private instance finiteMonoidStructures (n : ℕ) : Finite (Monoid (Fin n)) :=
  Finite.of_injective (fun m : Monoid (Fin n) => m.mul) (fun _ _ h => Monoid.ext h)

private theorem word_totallyBounded (A : Type*) [Finite A] :
    let _ := wordMetric A
    TotallyBounded (Set.univ : Set (FreeMonoid A)) := by
  classical
  let := wordMetric A
  apply Metric.totallyBounded_of_finite_discretization
  intro ε hε
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : 0 ≤ (1 / 2 : ℝ)) (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  let I := Σ k : Fin n, Monoid (Fin k.val) × (A → Fin k.val)
  let B := (i : I) → Fin i.1.val
  let : Fintype B := Fintype.ofFinite _
  let obs (w : FreeMonoid A) : B := fun i =>
    @FreeMonoid.lift A (Fin i.1.val) i.2.1 i.2.2 w
  refine ⟨B, inferInstance, fun w => obs w.val, ?_⟩
  intro x y hxy
  have hd : profiniteDist A x.val y.val ≤ (1 / 2 : ℝ) ^ n := by
    by_cases he : separatingCards A x.val y.val = ∅
    · simp [profiniteDist, he]
    · have hm := Nat.sInf_mem (Set.nonempty_iff_ne_empty.mpr he)
      have hmin : n ≤ sInf (separatingCards A x.val y.val) := by
        by_contra hc
        obtain ⟨m, φ, _, hne⟩ := hm
        let i : I := ⟨⟨sInf (separatingCards A x.val y.val), Nat.lt_of_not_ge hc⟩,
          m, fun a => φ (FreeMonoid.of a)⟩
        have hi := congrFun hxy i
        change (@FreeMonoid.lift A _ m (φ ∘ FreeMonoid.of)) x.val =
          (@FreeMonoid.lift A _ m (φ ∘ FreeMonoid.of)) y.val at hi
        rw [@FreeMonoid.lift_restrict A _ m φ] at hi
        exact hne hi
      rw [profiniteDist, ite_eq_right he]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) hmin
  exact hd.trans_lt hn

private theorem word_mul_uniform (A : Type*) :
    let _ := wordMetric A
    UniformContinuous (fun p : FreeMonoid A × FreeMonoid A => p.1 * p.2) := by
  let := wordMetric A
  apply Metric.uniformContinuous_iff.mpr
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  intro p q hpq
  have hp : dist p.1 q.1 < ε := (le_max_left _ _).trans_lt hpq
  have hq : dist p.2 q.2 < ε := (le_max_right _ _).trans_lt hpq
  exact (distance_triangle_max A (p.1 * p.2) (q.1 * p.2) (q.1 * q.2)).trans_lt
    (max_lt ((distance_mul_right A p.1 q.1 p.2).trans_lt hp)
      ((distance_mul_left A p.2 q.2 q.1).trans_lt hq))

private theorem hom_uniform (A M : Type*) [Monoid M] [Finite M]
    [UniformSpace M] [DiscreteUniformity M] (φ : FreeMonoid A →* M) :
    let _ := wordMetric A
    UniformContinuous φ := by
  let : Fintype M := Fintype.ofFinite M
  let := wordMetric A
  change Filter.Tendsto (fun p : FreeMonoid A × FreeMonoid A => (φ p.1, φ p.2))
    (uniformity (FreeMonoid A)) (uniformity M)
  rw [DiscreteUniformity.eq_principal_setRelId M, Filter.tendsto_principal]
  apply Filter.mem_of_superset
    (Metric.dist_mem_uniformity (pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (Fintype.card M)))
  rintro ⟨u, v⟩ huv
  change φ u = φ v
  by_contra hne
  obtain ⟨n, hn, hcard⟩ := card_mem_of_hom A M φ u v hne
  have hd := (pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hcard).trans (distance_card_bound A u v n hn)
  exact (not_lt_of_ge hd) huv

/-- **Existence and properties of the free profinite monoid.** Let `A` be a finite alphabet. Any
two distinct words over `A` are separated by some finite monoid; there is a pseudometric on
`A^*` whose distance is the profinite distance `d`, and for it `d` is an ultrametric with
`d(uw, vw) ≤ d(u, v)` and `d(wu, wv) ≤ d(u, v)`; `(A^*, d)` is totally bounded; the completion
of `(A^*, d)`, the profinite words, is compact; the product of `A^*` is uniformly continuous
and extends to a continuous product on the completion; and the completion with this product
is the free profinite monoid on `A`, in that every map from `A` into a finite discrete monoid
extends uniquely to a continuous monoid morphism.
Source: J.-É. Pin, _Mathematical Foundations of Automata Theory_, lecture notes,
version of March 24, 2025, Section X.2.1 (separation, Proposition X.2.2, the
definitions of `r` and `d`, Propositions X.2.3 and X.2.6), Section X.2.2
(the completion, Theorem X.2.8 and Proposition X.2.9) and Section X.2.3 (the
unique extension of a map on the alphabet, Proposition X.2.11). -/
public theorem profinite_metric_free_profinite_monoid
    (A : Type*) [Fintype A] :
    (∀ u v : FreeMonoid A, u ≠ v →
      ∃ (M : Type) (_ : Monoid M) (_ : Fintype M), Separates A M u v) ∧
    ∃ (_ps : PseudoMetricSpace (FreeMonoid A)),
      (∀ u v, dist u v = profiniteDist A u v) ∧
      IsUltrametricDist (FreeMonoid A) ∧
      (∀ u v w : FreeMonoid A, dist (u * w) (v * w) ≤ dist u v) ∧
      (∀ u v w : FreeMonoid A, dist (w * u) (w * v) ≤ dist u v) ∧
      TotallyBounded (Set.univ : Set (FreeMonoid A)) ∧
      CompactSpace (Completion (FreeMonoid A)) ∧
      UniformContinuous (fun p : FreeMonoid A × FreeMonoid A ↦ p.1 * p.2) ∧
      ∃ (e : Completion (FreeMonoid A))
        (mul : Completion (FreeMonoid A) → Completion (FreeMonoid A) →
          Completion (FreeMonoid A)),
        Continuous
          (fun p : Completion (FreeMonoid A) × Completion (FreeMonoid A) ↦ mul p.1 p.2) ∧
        (↑(1 : FreeMonoid A) : Completion (FreeMonoid A)) = e ∧
        (∀ u v : FreeMonoid A, mul ↑u ↑v = ↑(u * v)) ∧
        (∀ x y z : Completion (FreeMonoid A), mul (mul x y) z = mul x (mul y z)) ∧
        (∀ x : Completion (FreeMonoid A), mul e x = x) ∧
        (∀ x : Completion (FreeMonoid A), mul x e = x) ∧
        ∀ (M : Type*) [Monoid M] [Fintype M] [TopologicalSpace M]
          [DiscreteTopology M] (f : A → M),
          ∃! F : Completion (FreeMonoid A) → M,
            Continuous F ∧
              F e = 1 ∧
              (∀ x y, F (mul x y) = F x * F y) ∧
              ∀ a : A, F ↑(FreeMonoid.of a) = f a
    := by
  classical
  refine ⟨finite_separation A, wordMetric A, ?_⟩
  let := wordMetric A
  have htb := word_totallyBounded A
  have huc := word_mul_uniform A
  have hc : CompactSpace (Completion (FreeMonoid A)) := by
    constructor
    have himg := htb.image (Completion.uniformContinuous_coe (FreeMonoid A))
    have hcl := himg.closure.isCompact_of_isClosed isClosed_closure
    simpa only [Set.image_univ, Completion.denseRange_coe.closure_range] using hcl
  refine ⟨fun _ _ => rfl, ⟨distance_triangle_max A⟩,
    distance_mul_right A, distance_mul_left A, htb, hc, huc, ?_⟩
  let mul := Completion.map₂ (fun u v : FreeMonoid A => u * v)
  have hmul : Continuous (fun p : Completion (FreeMonoid A) ×
      Completion (FreeMonoid A) => mul p.1 p.2) :=
    (Completion.uniformContinuous_map₂ _).continuous
  have hcoe (u v : FreeMonoid A) : mul ↑u ↑v = ↑(u * v) :=
    Completion.map₂_coe_coe u v _ huc
  refine ⟨↑(1 : FreeMonoid A), mul, hmul, rfl, hcoe, ?_, ?_, ?_, ?_⟩
  · intro x y z
    refine Completion.induction_on₃ x y z ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intro u v w
      rw [hcoe, hcoe, hcoe, hcoe, mul_assoc]
  · intro x
    refine Completion.induction_on x ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intro u
      rw [hcoe, one_mul]
  · intro x
    refine Completion.induction_on x ?_ ?_
    · apply isClosed_eq <;> fun_prop
    · intro u
      rw [hcoe, mul_one]
  · intro M _ _ _ _ f
    let := uniformSpaceOfCompactR1 (γ := M)
    let φ := FreeMonoid.lift f
    have hφ : UniformContinuous φ := hom_uniform A M φ
    let F := Completion.extension φ
    have hF : Continuous F := Completion.continuous_extension
    have hFcoe (u : FreeMonoid A) : F ↑u = φ u := Completion.extension_coe hφ u
    have hFmul (x y : Completion (FreeMonoid A)) : F (mul x y) = F x * F y := by
      refine Completion.induction_on₂ x y ?_ ?_
      · apply isClosed_eq <;> fun_prop
      · intro u v
        rw [hcoe, hFcoe, hFcoe, hFcoe, map_mul]
    refine ⟨F, ⟨hF, ?_, hFmul, ?_⟩, ?_⟩
    · rw [hFcoe, map_one]
    · intro a
      rw [hFcoe, FreeMonoid.lift_eval_of]
    · rintro G ⟨hG, hGone, hGmul, hGof⟩
      apply Completion.ext hG hF
      intro u
      rw [hFcoe]
      induction u using FreeMonoid.inductionOn' with
      | one => exact hGone.trans φ.map_one.symm
      | of_mul a u ih =>
        rw [← hcoe, hGmul, hGof, ih, map_mul, FreeMonoid.lift_eval_of]

end Cslib.FreeProfiniteMonoidWanted
