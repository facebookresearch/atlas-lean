/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Algebra.Order.Pi
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Perron–Frobenius theory for homogeneous concave maps

Let `F` map the nonnegative cone `{x | 0 ≤ x}` of `ι → ℝ`, for a finite type `ι`, into itself,
and suppose that it is positively homogeneous of degree one and concave there. It satisfies
*condition C2* if for every nonempty proper subset `J` of `ι` some `i ∉ J` has `F (e_J) i > 0`,
where `e_J` is the indicator vector of `J`.

## Main definitions

* `ConcavePerronFrobenius.IsConcaveHomogeneous`: homogeneous concave self-maps of the cone.
* `ConcavePerronFrobenius.SatisfiesC2`: condition C2.
* `ConcavePerronFrobenius.shiftedPowerIter`: the shifted normalized power iteration.
* `ConcavePerronFrobenius.IsMConnected`: M-connectivity of a two-layer network.

## Main result

* `ConcavePerronFrobenius.IsConcaveHomogeneous.nonlinear_perron_frobenius`: for `F` continuous on
  the cone and satisfying condition C2, on at least two coordinates, `F` has an eigenvector with
  positive entries, unique up to scaling among the nonzero vectors of the cone, its eigenvalue is
  positive, and the shifted normalized power iteration converges to it from every start with
  positive entries.

## Implementation notes

Existence follows Wielandt's proof of the Perron–Frobenius theorem: it maximizes `t` over the
compact set of pairs `(t, x)`, with `x` a probability vector and `t • x ≤ x + F x`, and uses that
some iterate of `x ↦ x + F x` maps a given nonzero vector of the cone to a vector with positive
entries. Convergence follows from the monotonicity of the least and largest ratios to the
eigenvector along the iteration, and from the same strict positivity at a cluster point.

## References

* F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio, *Contact adaption during epidemics: a
  multilayer network formulation approach*, IEEE Transactions on Network Science and
  Engineering 6 (2019), Section 3: Definitions 1, 3 and 5, Lemmas 1 and 3, Theorems 3, 4 and 5.
* U. Krause, *Concave Perron–Frobenius theory and applications*, Nonlinear Analysis 47 (2001),
  1457–1466.
-/

@[expose] public section

open Finset Filter Topology

namespace ConcavePerronFrobenius

variable {ι : Type*}

-- The indicator vector `e_J` of a finite set `J`: `1` on `J` and `0` elsewhere.
def indicatorVec [DecidableEq ι] (J : Finset ι) : ι → ℝ := fun j => if j ∈ J then 1 else 0

/-- **Homogeneous concave self-map of the nonnegative cone.** A map `F` of `ι → ℝ` is a
*homogeneous concave self-map of the nonnegative cone* if it maps the cone `{x | 0 ≤ x}` into
itself, satisfies `F (c • x) = c • F x` for all `x ≥ 0` and `c ≥ 0`, and is concave on the cone
for the pointwise order: `F (a • x + b • y) ≥ a • F x + b • F y` for `x, y ≥ 0`, `a, b ≥ 0` and
`a + b = 1`. -/
structure IsConcaveHomogeneous (F : (ι → ℝ) → ι → ℝ) : Prop where
  /-- `F` maps the nonnegative cone into itself. -/
  nonneg : ∀ x, 0 ≤ x → 0 ≤ F x
  /-- `F` is positively homogeneous of degree one on the cone. -/
  homogeneous : ∀ x, 0 ≤ x → ∀ c : ℝ, 0 ≤ c → F (c • x) = c • F x
  /-- `F` is concave on the cone. -/
  concave : ConcaveOn ℝ (Set.Ici 0) F

/-- **Condition C2.** A map `F` of `ι → ℝ`, with `ι` finite, satisfies *condition C2* if for every
nonempty proper subset `J` of `ι` there is an `i ∉ J` with `F (e_J) i > 0`, where `e_J` is `1` on
`J` and `0` elsewhere. -/
def SatisfiesC2 [Fintype ι] [DecidableEq ι] (F : (ι → ℝ) → ι → ℝ) : Prop :=
  ∀ J : Finset ι, J.Nonempty → J ≠ Finset.univ → ∃ i ∉ J, 0 < F (indicatorVec J) i

namespace IsConcaveHomogeneous

variable {F : (ι → ℝ) → ι → ℝ}

-- `F 0 = 0`.
theorem map_zero (hF : IsConcaveHomogeneous F) : F 0 = 0 := by
  have h := hF.homogeneous 0 le_rfl 0 le_rfl
  simpa using h

-- Superadditivity on the cone (the source's Lemma 1).
theorem add_le (hF : IsConcaveHomogeneous F) {x y : ι → ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    F x + F y ≤ F (x + y) := by
  have h := hF.concave.2 (show x ∈ Set.Ici 0 from hx) (show y ∈ Set.Ici 0 from hy)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hxy : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y = (1 / 2 : ℝ) • (x + y) := by
    rw [smul_add]
  rw [hxy, hF.homogeneous _ (add_nonneg hx hy) _ (by norm_num), ← smul_add] at h
  have h2 := smul_le_smul_of_nonneg_left h (show (0 : ℝ) ≤ 2 by norm_num)
  simpa [smul_smul] using h2

-- Monotonicity on the cone (the source's Lemma 1).
theorem mono (hF : IsConcaveHomogeneous F) {x y : ι → ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    F x ≤ F y := by
  have hyx : 0 ≤ y - x := sub_nonneg.2 hxy
  have h := hF.add_le hx hyx
  rw [add_sub_cancel] at h
  exact le_trans (le_add_of_nonneg_right (hF.nonneg _ hyx)) h

theorem smul_le (hF : IsConcaveHomogeneous F) {x y : ι → ℝ} {c : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x)
    (hxy : c • x ≤ y) : c • F x ≤ F y := by
  rw [← hF.homogeneous x hx c hc]
  exact hF.mono (smul_nonneg hc hx) hxy

-- A nonnegative vector that is positive on a nonempty finite set `J` dominates a positive
-- multiple of `e_J`.
theorem exists_smul_indicatorVec_le [DecidableEq ι] {x : ι → ℝ} (hx : 0 ≤ x) {J : Finset ι}
    (hJ : J.Nonempty) (hpos : ∀ j ∈ J, 0 < x j) :
    ∃ ε : ℝ, 0 < ε ∧ ε • indicatorVec J ≤ x := by
  obtain ⟨j₀, hj₀, hmin⟩ := J.exists_min_image x hJ
  refine ⟨x j₀, hpos j₀ hj₀, fun j => ?_⟩
  by_cases hj : j ∈ J
  · simp [indicatorVec, hj, hmin j hj]
  · simp only [Pi.smul_apply, indicatorVec, hj, ite_false, smul_zero]
    exact hx j

-- Under condition C2, a nonzero vector of the cone with a zero entry has an entry `i` with
-- `x i = 0` and `F x i > 0` (the support grows).
theorem exists_zero_pos_of_C2 [Fintype ι] [DecidableEq ι] (hF : IsConcaveHomogeneous F)
    (hC2 : SatisfiesC2 F) {x : ι → ℝ} (hx : 0 ≤ x) (hx0 : x ≠ 0) (hz : ∃ i, x i = 0) :
    ∃ i, x i = 0 ∧ 0 < F x i := by
  classical
  set J := Finset.univ.filter (fun j => 0 < x j) with hJdef
  have hJne : J.Nonempty := by
    by_contra hne
    apply hx0
    funext j
    have : j ∉ J := fun hj => hne ⟨j, hj⟩
    simp only [hJdef, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at this
    exact le_antisymm this (hx j)
  have hJuniv : J ≠ Finset.univ := by
    obtain ⟨i, hi⟩ := hz
    intro h
    have : i ∈ J := h ▸ Finset.mem_univ i
    simp [hJdef, hi] at this
  obtain ⟨i, hiJ, hi⟩ := hC2 J hJne hJuniv
  obtain ⟨ε, hε, hle⟩ := exists_smul_indicatorVec_le hx hJne (fun j hj => by
    simpa [hJdef] using hj)
  have hind : 0 ≤ indicatorVec J := fun j => by unfold indicatorVec; split_ifs <;> norm_num
  have h := hF.smul_le hε.le hind hle
  refine ⟨i, ?_, ?_⟩
  · simp only [hJdef, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiJ
    exact le_antisymm hiJ (hx i)
  · have := h i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    nlinarith

-- Under condition C2, a nonzero eigenvector in the cone has positive entries.
theorem pos_of_eigenvector [Fintype ι] [DecidableEq ι] (hF : IsConcaveHomogeneous F)
    (hC2 : SatisfiesC2 F) {z : ι → ℝ} {μ : ℝ} (hz : 0 ≤ z) (hz0 : z ≠ 0)
    (hFz : F z = μ • z) : ∀ i, 0 < z i := by
  by_contra h
  simp only [not_forall, not_lt] at h
  obtain ⟨i₀, hi₀⟩ := h
  obtain ⟨i, hi, hpos⟩ :=
    hF.exists_zero_pos_of_C2 hC2 hz hz0 ⟨i₀, le_antisymm hi₀ (hz i₀)⟩
  rw [hFz] at hpos
  simp [hi] at hpos

-- Eigenvalues of positive eigenvectors are nonnegative.
theorem eigenvalue_nonneg [Nonempty ι] (hF : IsConcaveHomogeneous F) {z : ι → ℝ} {μ : ℝ}
    (hz : ∀ i, 0 < z i) (hFz : F z = μ • z) : 0 ≤ μ := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h := hF.nonneg z (fun j => (hz j).le) i
  rw [hFz] at h
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
  exact nonneg_of_mul_nonneg_left h (hz i)

-- Under condition C2, on at least two coordinates, the eigenvalue of a positive eigenvector is
-- positive.
theorem eigenvalue_pos [Fintype ι] [DecidableEq ι] [Nontrivial ι] (hF : IsConcaveHomogeneous F)
    (hC2 : SatisfiesC2 F) {z : ι → ℝ} {μ : ℝ} (hz : ∀ i, 0 < z i) (hFz : F z = μ • z) :
    0 < μ := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne ι
  have hJuniv : ({a} : Finset ι) ≠ Finset.univ := by
    intro h
    have : b ∈ ({a} : Finset ι) := h ▸ Finset.mem_univ b
    exact hab (Finset.mem_singleton.1 this).symm
  obtain ⟨i, -, hi⟩ := hC2 {a} (Finset.singleton_nonempty a) hJuniv
  have hind : 0 ≤ indicatorVec ({a} : Finset ι) := fun j => by
    unfold indicatorVec; split_ifs <;> norm_num
  have hle : (z a) • indicatorVec ({a} : Finset ι) ≤ z := fun j => by
    by_cases hj : j = a
    · subst hj; simp [indicatorVec]
    · simp [indicatorVec, hj, (hz j).le]
  have h := hF.smul_le (hz a).le hind hle i
  rw [hFz] at h
  simp only [Pi.smul_apply, smul_eq_mul] at h
  have hμ : 0 ≤ μ := hF.eigenvalue_nonneg hz hFz
  rcases hμ.lt_or_eq with hμ | hμ
  · exact hμ
  · rw [← hμ] at h
    have := mul_pos (hz a) hi
    linarith

-- Collatz–Wielandt bound: if `t * x i < F x i` wherever `x i > 0`, for some nonzero `x` in the
-- cone, then `t < μ`.
theorem lt_eigenvalue [Finite ι] (hF : IsConcaveHomogeneous F) {z : ι → ℝ} {μ : ℝ}
    (hz : ∀ i, 0 < z i) (hFz : F z = μ • z) {x : ι → ℝ} (hx : 0 ≤ x) (hx0 : x ≠ 0) {t : ℝ}
    (ht : ∀ i, 0 < x i → t * x i < F x i) : t < μ := by
  have := Fintype.ofFinite ι
  have hne : (Finset.univ : Finset ι).Nonempty := by
    by_contra h
    apply hx0
    funext i
    exact absurd ⟨i, Finset.mem_univ i⟩ h
  obtain ⟨k, -, hk⟩ := Finset.univ.exists_max_image (fun i => x i / z i) hne
  set s := x k / z k with hs
  have hxs : x ≤ s • z := fun i => by
    have := hk i (Finset.mem_univ i)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_le_iff₀ (hz i)] at this
    linarith
  have hxk : x k = s * z k := by rw [hs, div_mul_cancel₀ _ (hz k).ne']
  have hxkpos : 0 < x k := by
    by_contra hle
    rw [not_lt] at hle
    apply hx0
    funext i
    have h1 := hk i (Finset.mem_univ i)
    have h2 : x k / z k ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle (hz k).le
    have h3 : x i / z i ≤ 0 := le_trans h1 h2
    have h4 : x i ≤ 0 := by
      rwa [div_le_iff₀ (hz i), zero_mul] at h3
    exact le_antisymm h4 (hx i)
  have hs0 : 0 ≤ s := div_nonneg hxkpos.le (hz k).le
  have h1 := hF.mono hx hxs k
  rw [hF.homogeneous z (fun i => (hz i).le) s hs0, hFz] at h1
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  have h2 := ht k hxkpos
  have : t * x k < μ * x k := by
    calc t * x k < F x k := h2
      _ ≤ s * (μ * z k) := h1
      _ = μ * x k := by rw [hxk]; ring
  exact lt_of_mul_lt_mul_right this hxkpos.le

-- Two-sided Collatz–Wielandt bounds: if `t • x ≤ F x` (resp. `F x ≤ t • x`) for some `x` with
-- positive entries, then `t ≤ μ` (resp. `μ ≤ t`).
theorem le_eigenvalue_of_smul_le [Finite ι] [Nonempty ι] (hF : IsConcaveHomogeneous F)
    {z : ι → ℝ} {μ : ℝ} (hz : ∀ i, 0 < z i) (hFz : F z = μ • z) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) {t : ℝ} (ht : t • x ≤ F x) : t ≤ μ := by
  have := Fintype.ofFinite ι
  obtain ⟨k, -, hk⟩ := Finset.univ.exists_max_image (fun i => x i / z i) Finset.univ_nonempty
  set s := x k / z k with hs
  have hs0 : 0 < s := div_pos (hx k) (hz k)
  have hxs : x ≤ s • z := fun i => by
    have := hk i (Finset.mem_univ i)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [div_le_iff₀ (hz i)] at this
    linarith
  have hxk : x k = s * z k := by rw [hs, div_mul_cancel₀ _ (hz k).ne']
  have h1 := hF.mono (fun i => (hx i).le) hxs k
  rw [hF.homogeneous z (fun i => (hz i).le) s hs0.le, hFz] at h1
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  have h2 := ht k
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  have : t * x k ≤ μ * x k := by
    calc t * x k ≤ F x k := h2
      _ ≤ s * (μ * z k) := h1
      _ = μ * x k := by rw [hxk]; ring
  exact le_of_mul_le_mul_right this (hx k)

theorem eigenvalue_le_of_le_smul [Finite ι] [Nonempty ι] (hF : IsConcaveHomogeneous F)
    {z : ι → ℝ} {μ : ℝ} (hz : ∀ i, 0 < z i) (hFz : F z = μ • z) {x : ι → ℝ}
    (hx : ∀ i, 0 < x i) {t : ℝ} (ht : F x ≤ t • x) : μ ≤ t := by
  have := Fintype.ofFinite ι
  obtain ⟨k, -, hk⟩ := Finset.univ.exists_min_image (fun i => x i / z i) Finset.univ_nonempty
  set s := x k / z k with hs
  have hs0 : 0 < s := div_pos (hx k) (hz k)
  have hxs : s • z ≤ x := fun i => by
    have := hk i (Finset.mem_univ i)
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [le_div_iff₀ (hz i)] at this
    linarith
  have hxk : x k = s * z k := by rw [hs, div_mul_cancel₀ _ (hz k).ne']
  have h1 := hF.smul_le hs0.le (fun i => (hz i).le) hxs k
  rw [hFz] at h1
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  have h2 := ht k
  simp only [Pi.smul_apply, smul_eq_mul] at h2
  have : μ * x k ≤ t * x k := by
    calc μ * x k = s * (μ * z k) := by rw [hxk]; ring
      _ ≤ F x k := h1
      _ ≤ t * x k := h2
  exact le_of_mul_le_mul_right this (hx k)

-- If `z` and `w` are eigenvectors with positive entries, for `μ` and `ν`, then `ν ≤ μ`.
theorem eigenvalue_le_of_eigenvector [Finite ι] [Nonempty ι] (hF : IsConcaveHomogeneous F)
    {z w : ι → ℝ} {μ ν : ℝ} (hz : ∀ i, 0 < z i) (hw : ∀ i, 0 < w i) (hFz : F z = μ • z)
    (hFw : F w = ν • w) : ν ≤ μ :=
  hF.le_eigenvalue_of_smul_le hz hFz hw (le_of_eq hFw.symm)

-- Under condition C2, two eigenvectors with positive entries have the same eigenvalue and are
-- proportional.
theorem eq_smul_of_eigenvector [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hF : IsConcaveHomogeneous F) (hC2 : SatisfiesC2 F) {z w : ι → ℝ} {μ ν : ℝ}
    (hz : ∀ i, 0 < z i) (hw : ∀ i, 0 < w i) (hFz : F z = μ • z) (hFw : F w = ν • w) :
    μ = ν ∧ ∃ t : ℝ, 0 < t ∧ z = t • w := by
  have hμν : μ = ν := le_antisymm (hF.eigenvalue_le_of_eigenvector hw hz hFw hFz)
    (hF.eigenvalue_le_of_eigenvector hz hw hFz hFw)
  refine ⟨hμν, ?_⟩
  subst hμν
  obtain ⟨k, -, hk⟩ := Finset.univ.exists_min_image (fun i => z i / w i) Finset.univ_nonempty
  set t := z k / w k with ht
  have ht0 : 0 < t := div_pos (hz k) (hw k)
  refine ⟨t, ht0, ?_⟩
  set d := z - t • w with hd
  have hd0 : 0 ≤ d := fun i => by
    have := hk i (Finset.mem_univ i)
    simp only [hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    rw [le_div_iff₀ (hw i)] at this
    linarith
  have hdk : d k = 0 := by
    simp only [hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [ht, div_mul_cancel₀ _ (hw k).ne', sub_self]
  by_contra hne
  have hd_ne : d ≠ 0 := fun h => hne (by rw [← sub_eq_zero]; exact h)
  obtain ⟨i, hi0, hipos⟩ := hF.exists_zero_pos_of_C2 hC2 hd0 hd_ne ⟨k, hdk⟩
  have htw : 0 ≤ t • w := smul_nonneg ht0.le (fun j => (hw j).le)
  have hsum := hF.add_le htw hd0 i
  have hzd : t • w + d = z := by rw [hd]; abel
  rw [hzd, hFz, hF.homogeneous w (fun j => (hw j).le) t ht0.le, hFw] at hsum
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsum
  have hdi : z i = t * w i := by
    have := hi0
    simp only [hd, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  rw [hdi] at hsum
  linarith

-- The shifted map `x ↦ c • x + F x` is again a homogeneous concave self-map of the cone.
theorem shift (hF : IsConcaveHomogeneous F) {c : ℝ} (hc : 0 ≤ c) :
    IsConcaveHomogeneous (fun x => c • x + F x) where
  nonneg x hx := add_nonneg (smul_nonneg hc hx) (hF.nonneg x hx)
  homogeneous x hx a ha := by
    rw [hF.homogeneous x hx a ha, smul_add, smul_comm c a x]
  concave := by
    have hlin : ConcaveOn ℝ (Set.Ici (0 : ι → ℝ)) (fun x => c • x) :=
      (c • LinearMap.id : (ι → ℝ) →ₗ[ℝ] ι → ℝ).concaveOn (convex_Ici 0)
    exact hlin.add hF.concave

-- Iterates of a homogeneous concave self-map of the cone are homogeneous concave self-maps.
theorem iterate (hF : IsConcaveHomogeneous F) (m : ℕ) : IsConcaveHomogeneous F^[m] := by
  induction m with
  | zero =>
    exact ⟨fun x hx => hx, fun x _ c _ => rfl, concaveOn_id (convex_Ici 0)⟩
  | succ m ih =>
    rw [Function.iterate_succ']
    refine ⟨fun x hx => hF.nonneg _ (ih.nonneg x hx), fun x hx c hc => ?_, ?_⟩
    · simp only [Function.comp_apply]
      rw [ih.homogeneous x hx c hc, hF.homogeneous _ (ih.nonneg x hx) c hc]
    · refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab => ?_⟩
      simp only [Function.comp_apply]
      have hx' : (0 : ι → ℝ) ≤ F^[m] x := ih.nonneg x hx
      have hy' : (0 : ι → ℝ) ≤ F^[m] y := ih.nonneg y hy
      calc a • F (F^[m] x) + b • F (F^[m] y) ≤ F (a • F^[m] x + b • F^[m] y) :=
            hF.concave.2 (show F^[m] x ∈ Set.Ici 0 from hx') (show F^[m] y ∈ Set.Ici 0 from hy')
              ha hb hab
        _ ≤ F (F^[m] (a • x + b • y)) :=
            hF.mono (add_nonneg (smul_nonneg ha hx') (smul_nonneg hb hy'))
              (ih.concave.2 hx hy ha hb hab)

-- Under condition C2, some iterate of `x ↦ c • x + F x`, with `c > 0`, maps a given nonzero
-- vector of the cone to a vector with positive entries (the source's Theorem 3).
theorem exists_iterate_shift_pos [Fintype ι] [DecidableEq ι] (hF : IsConcaveHomogeneous F)
    (hC2 : SatisfiesC2 F) {c : ℝ} (hc : 0 < c) {b : ι → ℝ} (hb : 0 ≤ b) (hb0 : b ≠ 0) :
    ∃ m : ℕ, ∀ i, 0 < (fun x => c • x + F x)^[m] b i := by
  classical
  induction hn : (Finset.univ.filter (fun i => b i = 0)).card using Nat.strong_induction_on
    generalizing b with
  | _ n ih =>
    by_cases hz : ∃ i, b i = 0
    · obtain ⟨i, hi0, hipos⟩ := hF.exists_zero_pos_of_C2 hC2 hb hb0 hz
      set b' := c • b + F b with hb'def
      have hFb : 0 ≤ F b := hF.nonneg b hb
      have hb' : 0 ≤ b' := add_nonneg (smul_nonneg hc.le hb) hFb
      have hsupp : ∀ j, 0 < b j → 0 < b' j := fun j hj => by
        simp only [hb'def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        exact add_pos_of_pos_of_nonneg (mul_pos hc hj) (hFb j)
      have hb'i : 0 < b' i := by
        simp only [hb'def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hi0, mul_zero, zero_add]
        exact hipos
      have hlt : (Finset.univ.filter (fun j => b' j = 0)).card < n := by
        rw [← hn]
        apply Finset.card_lt_card
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨i, by simp [hi0], by simp [hb'i.ne']⟩
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          by_contra hne
          exact (hsupp j (lt_of_le_of_ne (hb j) (Ne.symm hne))).ne' hj
      have hb'0 : b' ≠ 0 := fun h => by simp [h] at hb'i
      obtain ⟨m, hm⟩ := ih _ hlt hb' hb'0 rfl
      exact ⟨m + 1, by rw [Function.iterate_succ_apply]; exact hm⟩
    · simp only [not_exists] at hz
      exact ⟨0, fun i => lt_of_le_of_ne (hb i) (Ne.symm (hz i))⟩

-- The compact set of probability vectors.
private theorem isCompact_probVec [Fintype ι] :
    IsCompact {x : ι → ℝ | 0 ≤ x ∧ ∑ i, x i = 1} := by
  have hclosed : IsClosed {x : ι → ℝ | 0 ≤ x ∧ ∑ i, x i = 1} :=
    (isClosed_le continuous_const continuous_id).inter
      (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
  refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset hclosed ?_
  rintro x ⟨hx0, hx1⟩
  refine ⟨hx0, fun i => ?_⟩
  have := Finset.single_le_sum (fun j _ => hx0 j) (Finset.mem_univ i)
  simp only [Pi.one_apply]
  linarith

-- Under condition C2 and continuity on the cone, `F` has an eigenvector with positive entries.
theorem exists_pos_eigenvector [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hF : IsConcaveHomogeneous F) (hC2 : SatisfiesC2 F) (hcont : ContinuousOn F (Set.Ici 0)) :
    ∃ z : ι → ℝ, (∀ i, 0 < z i) ∧ ∃ μ : ℝ, F z = μ • z := by
  classical
  set H : (ι → ℝ) → ι → ℝ := fun x => (1 : ℝ) • x + F x with hHdef
  have hH : IsConcaveHomogeneous H := hF.shift zero_le_one
  set Δ : Set (ι → ℝ) := {x | 0 ≤ x ∧ ∑ i, x i = 1} with hΔdef
  have hΔ : IsCompact Δ := isCompact_probVec
  have hΔcone : Δ ⊆ Set.Ici 0 := fun x hx => hx.1
  have hHcont : ContinuousOn H (Set.Ici 0) :=
    (continuousOn_id.const_smul (1 : ℝ)).add hcont
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hΔne : (Pi.single i₀ 1 : ι → ℝ) ∈ Δ := by
    refine ⟨fun j => ?_, by simp⟩
    by_cases hj : j = i₀
    · subst hj; simp
    · simp [hj]
  obtain ⟨C, hC⟩ := hΔ.exists_bound_of_continuousOn (hHcont.mono hΔcone)
  have hC0 : 0 ≤ C := le_trans (norm_nonneg _) (hC _ hΔne)
  have hHle : ∀ x ∈ Δ, ∀ i, H x i ≤ C := fun x hx i =>
    le_trans (le_trans (le_abs_self _) (le_of_eq (Real.norm_eq_abs _).symm))
      (le_trans (norm_le_pi_norm (H x) i) (hC x hx))
  set n : ℝ := (Fintype.card ι : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set B : ℝ := n * C with hB
  -- every `t ≥ 0` with `t • x ≤ H x` for some `x ∈ Δ` is at most `B`
  have hbound : ∀ t : ℝ, ∀ x ∈ Δ, 0 ≤ t → t • x ≤ H x → t ≤ B := by
    intro t x hx ht htx
    obtain ⟨i, hi⟩ : ∃ i, 1 / n ≤ x i := by
      by_contra h
      simp only [not_exists, not_le] at h
      have hlt : ∑ i, x i < ∑ _i : ι, 1 / n :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
      rw [hx.2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← hn] at hlt
      rw [mul_one_div_cancel hnpos.ne'] at hlt
      exact lt_irrefl _ hlt
    have h1 := htx i
    simp only [Pi.smul_apply, smul_eq_mul] at h1
    have h2 := hHle x hx i
    have h3 : t * (1 / n) ≤ t * x i := mul_le_mul_of_nonneg_left hi ht
    have h4 : t / n ≤ C := by rw [div_eq_mul_one_div]; linarith
    rw [div_le_iff₀ hnpos] at h4
    rw [hB]; linarith
  set K : Set (ℝ × (ι → ℝ)) :=
    (Set.Icc 0 B ×ˢ Δ) ∩ (fun p => H p.2 - p.1 • p.2) ⁻¹' Set.Ici 0 with hKdef
  have hKcompact : IsCompact K := by
    refine (isCompact_Icc.prod hΔ).of_isClosed_subset ?_ Set.inter_subset_left
    refine ContinuousOn.preimage_isClosed_of_isClosed ?_ (isClosed_Icc.prod hΔ.isClosed)
      isClosed_Ici
    refine ContinuousOn.sub ?_ (continuous_fst.smul continuous_snd).continuousOn
    exact hHcont.comp continuous_snd.continuousOn (fun p hp => hΔcone hp.2)
  have hKne : K.Nonempty := by
    refine ⟨(0, Pi.single i₀ 1), ⟨⟨⟨le_rfl, mul_nonneg hnpos.le hC0⟩, hΔne⟩, ?_⟩⟩
    simp only [Set.mem_preimage, Set.mem_Ici, zero_smul, sub_zero]
    exact hH.nonneg _ hΔne.1
  obtain ⟨⟨r, z⟩, hrz, hmax⟩ := hKcompact.exists_isMaxOn hKne continuous_fst.continuousOn
  obtain ⟨⟨⟨hr0, -⟩, hzΔ⟩, hrzle⟩ := hrz
  simp only [Set.mem_preimage, Set.mem_Ici, sub_nonneg] at hrzle
  have hz0 : 0 ≤ z := hzΔ.1
  have hzne : z ≠ 0 := fun h => by
    have := hzΔ.2
    simp [h] at this
  -- `z` is an eigenvector of `H` for `r`
  have hHz : H z = r • z := by
    by_contra hne
    set d := H z - r • z with hd
    have hd0 : 0 ≤ d := sub_nonneg.2 hrzle
    have hdne : d ≠ 0 := fun h => hne (sub_eq_zero.1 h)
    obtain ⟨m, hm⟩ := hF.exists_iterate_shift_pos hC2 one_pos hd0 hdne
    have hGm := hH.iterate m
    set w := H^[m] z with hw
    have hw0 : 0 ≤ w := hGm.nonneg z hz0
    have hrz' : 0 ≤ r • z := smul_nonneg hr0 hz0
    have hsplit : H w = H^[m] (r • z + d) := by
      rw [hw, ← Function.iterate_succ_apply' H m z, Function.iterate_succ_apply, hd,
        add_sub_cancel]
    have hgt : ∀ i, r * w i < H w i := fun i => by
      have h1 := hGm.add_le hrz' hd0 i
      rw [← hsplit, hGm.homogeneous z hz0 r hr0] at h1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      have h2 := hm i
      linarith
    have hwne : w ≠ 0 := fun h => by
      have := hgt i₀
      rw [h, hH.map_zero] at this
      simp at this
    set S := ∑ i, w i with hS
    have hSpos : 0 < S := by
      obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
        by_contra h
        simp only [not_exists, not_not] at h
        exact hwne (funext h)
      exact lt_of_lt_of_le (lt_of_le_of_ne (hw0 j) (Ne.symm hj))
        (Finset.single_le_sum (fun k _ => hw0 k) (Finset.mem_univ j))
    set w' := (1 / S) • w with hw'
    have hw'0 : 0 ≤ w' := smul_nonneg (by positivity) hw0
    have hw'Δ : w' ∈ Δ := by
      refine ⟨hw'0, ?_⟩
      simp only [hw', Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, ← hS]
      field_simp
    have hHw' : H w' = (1 / S) • H w := hH.homogeneous w hw0 _ (by positivity)
    have hgt' : ∀ i, r * w' i < H w' i := fun i => by
      rw [hHw']
      simp only [hw', Pi.smul_apply, smul_eq_mul]
      have := hgt i
      have hS' : 0 < 1 / S := by positivity
      nlinarith
    obtain ⟨k, -, hk⟩ := Finset.univ.exists_min_image (fun i => H w' i - r * w' i)
      Finset.univ_nonempty
    set ε := H w' k - r * w' k with hε
    have hεpos : 0 < ε := by have := hgt' k; rw [hε]; linarith
    have hle1 : ∀ i, w' i ≤ 1 := fun i => by
      have := Finset.single_le_sum (fun j _ => hw'0 j) (Finset.mem_univ i)
      rw [hw'Δ.2] at this
      exact this
    have hmem : (r + ε) • w' ≤ H w' := fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]
      have h1 := hk i (Finset.mem_univ i)
      have h2 : ε * w' i ≤ ε := by
        have := mul_le_mul_of_nonneg_left (hle1 i) hεpos.le
        linarith
      linarith
    have hK' : (r + ε, w') ∈ K := by
      refine ⟨⟨⟨by linarith, hbound _ _ hw'Δ (by linarith) hmem⟩, hw'Δ⟩, ?_⟩
      simp only [Set.mem_preimage, Set.mem_Ici, sub_nonneg]
      exact hmem
    have h' : r + ε ≤ r := hmax hK'
    linarith
  refine ⟨z, hF.pos_of_eigenvector hC2 hz0 hzne (μ := r - 1) ?_, r - 1, ?_⟩ <;>
  · have h := hHz
    simp only [hHdef, one_smul] at h
    rw [sub_smul, one_smul, ← h]
    abel

end IsConcaveHomogeneous

section MConnectivity

/-! ### Two-layer networks and M-connectivity

A two-layer network on the node set `ι` is a pair of matrices `A`, `B`, where `A i j > 0`
(resp. `B i j > 0`) means that `j` acts on `i` in the first (resp. second) layer. -/

-- The link relation of the aggregated graph on the hypernodes of a partition, given by a relation
-- `R` (`R a b` when `a` and `b` lie in the same hypernode): the hypernode of `a` links to the
-- hypernode of `b` when some node `i` in the hypernode of `b` has `A i j₁ > 0` and `B i j₂ > 0`
-- for some nodes `j₁`, `j₂` in the hypernode of `a`.
def hyperLink (A B : ι → ι → ℝ) (R : ι → ι → Prop) (a b : ι) : Prop :=
  ∃ i, R i b ∧ ∃ j₁ j₂, R j₁ a ∧ R j₂ a ∧ 0 < A i j₁ ∧ 0 < B i j₂

-- Reachability in the aggregated graph, moving freely within a hypernode.
def hyperReach (A B : ι → ι → ℝ) (R : ι → ι → Prop) : ι → ι → Prop :=
  Relation.ReflTransGen fun a b => R a b ∨ hyperLink A B R a b

-- The hypernodes of the aggregated graphs `𝐆¹, 𝐆², …`: `hyperRel A B 0` is equality (the single
-- nodes of `𝐆¹`), and the hypernodes of `𝐆ᵏ⁺²` are the strongly connected components of `𝐆ᵏ⁺¹`.
def hyperRel (A B : ι → ι → ℝ) : ℕ → ι → ι → Prop
  | 0 => Eq
  | k + 1 => fun a b => hyperReach A B (hyperRel A B k) a b ∧ hyperReach A B (hyperRel A B k) b a

/-- **M-connectivity of a two-layer network.** A two-layer network `(A, B)` on the nodes `ι` is
*M-connected* if some graph of the following sequence is strongly connected. The graph `𝐆¹` has
the single nodes as hypernodes; given `𝐆ᵏ`, the graph `𝐆ᵏ⁺¹` has the strongly connected
components of `𝐆ᵏ` as hypernodes. In each graph a hypernode `J` links to a hypernode `I` when some
node `i ∈ I` has `A i j₁ > 0` and `B i j₂ > 0` for some `j₁, j₂ ∈ J`. Strong connectivity of the
intersection graph, with a link `j → i` when `A i j > 0` and `B i j > 0`, implies M-connectivity
(`isMConnected_of_intersection`), and M-connectivity implies the strong connectivity of both
layers (`IsMConnected.reflTransGen_left`, `IsMConnected.reflTransGen_right`). -/
def IsMConnected (A B : ι → ι → ℝ) : Prop :=
  ∃ k, ∀ a b, hyperReach A B (hyperRel A B k) a b

-- Reachability from `J` stays in `J` when no node outside `J` is acted on from `J` through both
-- layers.
private theorem hyperReach_mem {A B : ι → ι → ℝ} {J : Set ι}
    (hJ : ∀ i ∉ J, ∀ j₁ ∈ J, ∀ j₂ ∈ J, ¬(0 < A i j₁ ∧ 0 < B i j₂)) {R : ι → ι → Prop}
    (hR : ∀ a b, R a b → (a ∈ J ↔ b ∈ J)) {a b : ι} (hab : hyperReach A B R a b)
    (ha : a ∈ J) : b ∈ J := by
  induction hab with
  | refl => exact ha
  | tail _ hstep ih =>
    rcases hstep with h | ⟨i, hib, j₁, j₂, hj₁, hj₂, hA, hB⟩
    · exact (hR _ _ h).1 ih
    · have h1 : j₁ ∈ J := (hR _ _ hj₁).2 ih
      have h2 : j₂ ∈ J := (hR _ _ hj₂).2 ih
      by_cases hi : i ∈ J
      · exact (hR _ _ hib).1 hi
      · exact absurd ⟨hA, hB⟩ (hJ i hi j₁ h1 j₂ h2)

private theorem hyperRel_mem {A B : ι → ι → ℝ} {J : Set ι}
    (hJ : ∀ i ∉ J, ∀ j₁ ∈ J, ∀ j₂ ∈ J, ¬(0 < A i j₁ ∧ 0 < B i j₂)) :
    ∀ k a b, hyperRel A B k a b → (a ∈ J ↔ b ∈ J) := by
  intro k
  induction k with
  | zero => intro a b h; rw [show b = a from (h : a = b).symm]
  | succ k ih =>
    intro a b h
    exact ⟨hyperReach_mem hJ ih h.1, hyperReach_mem hJ ih h.2⟩

-- M-connectivity splits every cut through both layers: for every nonempty proper set `J` of
-- nodes, some `i ∉ J` has `A i j₁ > 0` and `B i j₂ > 0` for some `j₁, j₂ ∈ J`.
theorem IsMConnected.exists_both {A B : ι → ι → ℝ} (h : IsMConnected A B) (J : Set ι)
    (hJ : J.Nonempty) (hJ' : J ≠ Set.univ) :
    ∃ i ∉ J, ∃ j₁ ∈ J, ∃ j₂ ∈ J, 0 < A i j₁ ∧ 0 < B i j₂ := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have hJ2 : ∀ i ∉ J, ∀ j₁ ∈ J, ∀ j₂ ∈ J, ¬(0 < A i j₁ ∧ 0 < B i j₂) :=
    fun i hi j₁ h₁ j₂ h₂ hAB => hno i hi j₁ h₁ j₂ h₂ hAB.1 hAB.2
  obtain ⟨k, hk⟩ := h
  obtain ⟨a, ha⟩ := hJ
  obtain ⟨b, hb⟩ : ∃ b, b ∉ J := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact hJ' (Set.eq_univ_of_forall hall)
  exact hb (hyperReach_mem hJ2 (hyperRel_mem hJ2 k) (hk a b) ha)

/-- **A strongly connected intersection graph gives M-connectivity.** Let `(A, B)` be a two-layer
network on the nodes `ι`, and give its intersection graph a link `j → i` when `A i j > 0` and
`B i j > 0`. If the intersection graph is strongly connected, that is, for all nodes `a` and `b`
there is a path from `a` to `b` along its links (`Relation.ReflTransGen`), then `(A, B)` is
M-connected (`IsMConnected`).

Source: F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio, "Contact adaption during
epidemics: a multilayer network formulation approach", IEEE Transactions on Network Science and
Engineering 6 (2019), Section 3.2, the paragraph after Definition 5, which states this
sufficient condition for a finite set of nodes. -/
theorem isMConnected_of_intersection {A B : ι → ι → ℝ}
    (h : ∀ a b, Relation.ReflTransGen (fun j i => 0 < A i j ∧ 0 < B i j) a b) :
    IsMConnected A B := by
  refine ⟨0, fun a b => ?_⟩
  induction h a b with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hji ih =>
    exact Relation.ReflTransGen.tail ih (Or.inr ⟨_, rfl, _, _, rfl, rfl, hji.1, hji.2⟩)

/-- **The first layer of an M-connected network is strongly connected.** If a two-layer network
`(A, B)` on the nodes `ι` is M-connected (`IsMConnected`), then its first layer, with a link
`j → i` when `A i j > 0`, is strongly connected: for all nodes `a` and `b` there is a path from `a`
to `b` along its links (`Relation.ReflTransGen`).

Source: F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio, "Contact adaption during
epidemics: a multilayer network formulation approach", IEEE Transactions on Network Science and
Engineering 6 (2019), Section 3.2, the paragraph after Definition 5, which states, for a
finite set of nodes, that both layers being strongly connected is necessary for M-connectivity. -/
theorem IsMConnected.reflTransGen_left {A B : ι → ι → ℝ} (h : IsMConnected A B) (a b : ι) :
    Relation.ReflTransGen (fun j i => 0 < A i j) a b := by
  by_contra hab
  set J : Set ι := {c | Relation.ReflTransGen (fun j i => 0 < A i j) a c} with hJ
  have hJne : J.Nonempty := ⟨a, Relation.ReflTransGen.refl⟩
  have hJ' : J ≠ Set.univ := fun hu => hab (hu ▸ Set.mem_univ b : b ∈ J)
  obtain ⟨i, hi, j₁, hj₁, -, -, hA, -⟩ := h.exists_both J hJne hJ'
  exact hi (Relation.ReflTransGen.tail hj₁ hA)

/-- **The second layer of an M-connected network is strongly connected.** If a two-layer network
`(A, B)` on the nodes `ι` is M-connected (`IsMConnected`), then its second layer, with a link
`j → i` when `B i j > 0`, is strongly connected: for all nodes `a` and `b` there is a path from `a`
to `b` along its links (`Relation.ReflTransGen`).

Source: F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio, "Contact adaption during
epidemics: a multilayer network formulation approach", IEEE Transactions on Network Science and
Engineering 6 (2019), Section 3.2, the paragraph after Definition 5, which states, for a
finite set of nodes, that both layers being strongly connected is necessary for M-connectivity. -/
theorem IsMConnected.reflTransGen_right {A B : ι → ι → ℝ} (h : IsMConnected A B) (a b : ι) :
    Relation.ReflTransGen (fun j i => 0 < B i j) a b := by
  by_contra hab
  set J : Set ι := {c | Relation.ReflTransGen (fun j i => 0 < B i j) a c} with hJ
  have hJne : J.Nonempty := ⟨a, Relation.ReflTransGen.refl⟩
  have hJ' : J ≠ Set.univ := fun hu => hab (hu ▸ Set.mem_univ b : b ∈ J)
  obtain ⟨i, hi, -, -, j₂, hj₂, -, hB⟩ := h.exists_both J hJne hJ'
  exact hi (Relation.ReflTransGen.tail hj₂ hB)

-- Chains of positive entries give positive entries of powers.
private theorem pow_apply_pos_of_transGen [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) {a b : ι} (h : Relation.TransGen (fun j i => 0 < A i j) a b) :
    ∃ k > 0, 0 < (A ^ k) b a := by
  induction h with
  | single hab => exact ⟨1, one_pos, by simpa using hab⟩
  | @tail c d _ hcd ih =>
    obtain ⟨k, -, hpos⟩ := ih
    refine ⟨k + 1, k.succ_pos, ?_⟩
    rw [pow_succ', Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos hcd hpos)
      (Finset.single_le_sum (f := fun x => A d x * (A ^ k) x a)
        (fun x _ => mul_nonneg (hA d x) (Matrix.pow_apply_nonneg hA k x a)) (Finset.mem_univ c))

-- On at least two nodes, the layers of an M-connected network with nonnegative entries are
-- irreducible matrices.
theorem IsMConnected.isIrreducible_left [Finite ι] [Nontrivial ι] {A B : Matrix ι ι ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (h : IsMConnected A B) : A.IsIrreducible := by
  classical
  have := Fintype.ofFinite ι
  rw [Matrix.isIrreducible_iff_exists_pow_pos hA]
  intro i j
  have ht : Relation.TransGen (fun j i => 0 < A i j) j i := by
    by_cases hij : i = j
    · subst hij
      obtain ⟨k, hk⟩ := exists_ne i
      exact ((Relation.reflTransGen_iff_eq_or_transGen.1 (h.reflTransGen_left i k)).resolve_left
        hk).trans
        ((Relation.reflTransGen_iff_eq_or_transGen.1 (h.reflTransGen_left k i)).resolve_left
          (Ne.symm hk))
    · exact (Relation.reflTransGen_iff_eq_or_transGen.1 (h.reflTransGen_left j i)).resolve_left
        hij
  exact pow_apply_pos_of_transGen hA ht

theorem IsMConnected.isIrreducible_right [Finite ι] [Nontrivial ι] {A B : Matrix ι ι ℝ}
    (hB : ∀ i j, 0 ≤ B i j) (h : IsMConnected A B) : B.IsIrreducible := by
  classical
  have := Fintype.ofFinite ι
  rw [Matrix.isIrreducible_iff_exists_pow_pos hB]
  intro i j
  have ht : Relation.TransGen (fun j i => 0 < B i j) j i := by
    by_cases hij : i = j
    · subst hij
      obtain ⟨k, hk⟩ := exists_ne i
      exact ((Relation.reflTransGen_iff_eq_or_transGen.1 (h.reflTransGen_right i k)).resolve_left
        hk).trans
        ((Relation.reflTransGen_iff_eq_or_transGen.1 (h.reflTransGen_right k i)).resolve_left
          (Ne.symm hk))
    · exact (Relation.reflTransGen_iff_eq_or_transGen.1 (h.reflTransGen_right j i)).resolve_left
        hij
  exact pow_apply_pos_of_transGen hB ht

end MConnectivity

section Convergence

-- The Euclidean normalization `(√(∑ i, y i ^ 2))⁻¹ • y` of a vector `y` of `ι → ℝ`.
noncomputable def l2Normalize [Fintype ι] (y : ι → ℝ) : ι → ℝ := (√(∑ i, y i ^ 2))⁻¹ • y

/-- **Shifted normalized power iteration.** For a map `F` of `ι → ℝ`, with `ι` finite, a shift `c`
and a start `z₀`: `z 0 = z₀` and `z (k + 1) = (F (z k) + c • z k) / ‖F (z k) + c • z k‖₂`, where
`‖y‖₂ = √(∑ i, y i ^ 2)` is the Euclidean norm (and `y / 0 = 0`). -/
noncomputable def shiftedPowerIter [Fintype ι] (F : (ι → ℝ) → ι → ℝ) (c : ℝ) (z₀ : ι → ℝ) :
    ℕ → ι → ℝ
  | 0 => z₀
  | k + 1 => l2Normalize (F (shiftedPowerIter F c z₀ k) + c • shiftedPowerIter F c z₀ k)

-- Normalization ignores positive factors.
theorem l2Normalize_smul [Fintype ι] (y : ι → ℝ) {a : ℝ} (ha : 0 < a) :
    l2Normalize (a • y) = l2Normalize y := by
  unfold l2Normalize
  have hsum : ∑ i, (a • y) i ^ 2 = a ^ 2 * ∑ i, y i ^ 2 := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]
  rw [hsum, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha.le, smul_smul, mul_inv]
  congr 1
  field_simp

-- `l2Normalize` is continuous at every nonzero vector.
theorem continuousAt_l2Normalize [Fintype ι] {y : ι → ℝ} (hy : y ≠ 0) :
    ContinuousAt l2Normalize y := by
  have hs : 0 < ∑ i, y i ^ 2 := by
    obtain ⟨j, hj⟩ : ∃ j, y j ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hy (funext h)
    exact lt_of_lt_of_le (by positivity) (Finset.single_le_sum (fun k _ => sq_nonneg (y k))
      (Finset.mem_univ j))
  have hcont : Continuous fun y : ι → ℝ => √(∑ i, y i ^ 2) :=
    Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)
  exact ((hcont.continuousAt.inv₀ (Real.sqrt_pos.2 hs).ne').smul continuousAt_id)

variable {F : (ι → ℝ) → ι → ℝ}

-- The least ratio `x i / z i`.
private noncomputable def minRatio [Fintype ι] [Nonempty ι] (z x : ι → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i => x i / z i

-- The largest ratio `x i / z i`.
private noncomputable def maxRatio [Fintype ι] [Nonempty ι] (z x : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i => x i / z i

private theorem minRatio_smul_le [Fintype ι] [Nonempty ι] {z : ι → ℝ} (hz : ∀ i, 0 < z i)
    (x : ι → ℝ) : minRatio z x • z ≤ x := fun i => by
  have h := Finset.inf'_le (fun i => x i / z i) (Finset.mem_univ i)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← le_div_iff₀ (hz i)]
  exact h

private theorem le_minRatio [Fintype ι] [Nonempty ι] {z : ι → ℝ} (hz : ∀ i, 0 < z i)
    {x : ι → ℝ} {t : ℝ} (h : t • z ≤ x) : t ≤ minRatio z x := by
  refine Finset.le_inf' _ _ fun i _ => ?_
  rw [le_div_iff₀ (hz i)]
  simpa using h i

private theorem le_maxRatio_smul [Fintype ι] [Nonempty ι] {z : ι → ℝ} (hz : ∀ i, 0 < z i)
    (x : ι → ℝ) : x ≤ maxRatio z x • z := fun i => by
  have h := Finset.le_sup' (fun i => x i / z i) (Finset.mem_univ i)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← div_le_iff₀ (hz i)]
  exact h

private theorem maxRatio_le [Fintype ι] [Nonempty ι] {z : ι → ℝ} (hz : ∀ i, 0 < z i)
    {x : ι → ℝ} {t : ℝ} (h : x ≤ t • z) : maxRatio z x ≤ t := by
  refine Finset.sup'_le _ _ fun i _ => ?_
  rw [div_le_iff₀ (hz i)]
  simpa using h i

private theorem minRatio_le_maxRatio [Fintype ι] [Nonempty ι] {z : ι → ℝ} (hz : ∀ i, 0 < z i)
    (x : ι → ℝ) : minRatio z x ≤ maxRatio z x := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have h1 := minRatio_smul_le hz x i
  have h2 := le_maxRatio_smul hz x i
  simp only [Pi.smul_apply, smul_eq_mul] at h1 h2
  exact le_of_mul_le_mul_right (h1.trans h2) (hz i)

-- Iterates of a map continuous on the cone and mapping it into itself are continuous there.
private theorem continuousOn_iterate {G : (ι → ℝ) → ι → ℝ} (hG : ContinuousOn G (Set.Ici 0))
    (hmaps : ∀ x, 0 ≤ x → 0 ≤ G x) (m : ℕ) : ContinuousOn G^[m] (Set.Ici 0) := by
  induction m with
  | zero => exact continuousOn_id
  | succ m ih =>
    rw [Function.iterate_succ']
    refine hG.comp ih fun x hx => ?_
    clear ih
    induction m generalizing x with
    | zero => exact hx
    | succ m ihm =>
      rw [Function.iterate_succ_apply']
      exact hmaps _ (ihm x hx)

-- Convergence of the shifted normalized power iteration to the normalized Perron eigenvector.
theorem tendsto_shiftedPowerIter [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (hF : IsConcaveHomogeneous F) (hC2 : SatisfiesC2 F) (hcont : ContinuousOn F (Set.Ici 0))
    {z : ι → ℝ} {μ : ℝ} (hz : ∀ i, 0 < z i) (hFz : F z = μ • z) {c : ℝ} (hc : 0 < c)
    {z₀ : ι → ℝ} (hz₀ : ∀ i, 0 < z₀ i) :
    Tendsto (shiftedPowerIter F c z₀) atTop (𝓝 (l2Normalize z)) := by
  classical
  set H : (ι → ℝ) → ι → ℝ := fun x => c • x + F x with hHdef
  have hH : IsConcaveHomogeneous H := hF.shift hc.le
  have hHcont : ContinuousOn H (Set.Ici 0) := (continuousOn_id.const_smul c).add hcont
  have hz0 : 0 ≤ z := fun i => (hz i).le
  have hμ : 0 ≤ μ := hF.eigenvalue_nonneg hz hFz
  set ρ : ℝ := c + μ with hρ
  have hρpos : 0 < ρ := by rw [hρ]; linarith
  have hHz : H z = ρ • z := by simp only [hHdef, hFz, hρ, add_smul]
  have hHmz : ∀ m : ℕ, H^[m] z = (ρ ^ m) • z := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, hH.homogeneous z hz0 _ (by positivity), hHz,
        smul_smul, pow_succ]
  -- iterates of `z₀` have positive entries
  have hpos : ∀ k : ℕ, ∀ y : ι → ℝ, (∀ i, 0 < y i) → ∀ i, 0 < H^[k] y i := by
    intro k
    induction k with
    | zero => intro y hy; exact hy
    | succ k ih =>
      intro y hy i
      rw [Function.iterate_succ_apply]
      apply ih
      intro j
      simp only [hHdef, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_pos_of_pos_of_nonneg (mul_pos hc (hy j)) (hF.nonneg y (fun l => (hy l).le) j)
  -- the scaled iterates `x k = ρ⁻ᵏ • Hᵏ z₀`
  set x : ℕ → ι → ℝ := fun k => (ρ ^ k)⁻¹ • H^[k] z₀ with hxdef
  have hxpos : ∀ k i, 0 < x k i := fun k i => by
    simp only [hxdef, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (by positivity) (hpos k z₀ hz₀ i)
  have hx0 : ∀ k, 0 ≤ x k := fun k i => (hxpos k i).le
  have hxshift : ∀ k m, x (k + m) = (ρ ^ m)⁻¹ • H^[m] (x k) := fun k m => by
    simp only [hxdef]
    rw [(hH.iterate m).homogeneous _ ((hH.iterate k).nonneg z₀ fun i => (hz₀ i).le) _
      (by positivity), smul_smul, ← Function.iterate_add_apply, add_comm m k, pow_add,
      mul_inv]
    congr 1
    ring
  have hxsucc : ∀ k, x (k + 1) = ρ⁻¹ • H (x k) := fun k => by
    rw [hxshift k 1]; simp
  -- the iteration is the normalization of the scaled iterates
  have hiter : ∀ k, shiftedPowerIter F c z₀ (k + 1) = l2Normalize (x (k + 1)) := by
    intro k
    induction k with
    | zero =>
      simp only [shiftedPowerIter, hxdef, zero_add, pow_one, Function.iterate_one]
      rw [l2Normalize_smul _ (inv_pos.2 hρpos), hHdef, add_comm]
    | succ k ih =>
      rw [shiftedPowerIter, ih]
      have hsum : F (l2Normalize (x (k + 1))) + c • l2Normalize (x (k + 1)) =
          H (l2Normalize (x (k + 1))) := by rw [hHdef, add_comm]
      rw [hsum]
      unfold l2Normalize
      set s := √(∑ i, x (k + 1) i ^ 2) with hs
      have hspos : 0 < s := by
        rw [hs]; apply Real.sqrt_pos.2
        obtain ⟨i⟩ := ‹Nonempty ι›
        exact lt_of_lt_of_le (pow_pos (hxpos (k + 1) i) 2)
          (Finset.single_le_sum (fun j _ => sq_nonneg (x (k + 1) j)) (Finset.mem_univ i))
      rw [hH.homogeneous _ (hx0 (k + 1)) _ (inv_pos.2 hspos).le]
      change l2Normalize (s⁻¹ • H (x (k + 1))) = l2Normalize (x (k + 1 + 1))
      rw [l2Normalize_smul _ (inv_pos.2 hspos), hxsucc (k + 1),
        l2Normalize_smul _ (inv_pos.2 hρpos)]
  -- ratio bounds
  set a : ℕ → ℝ := fun k => minRatio z (x k) with hadef
  set b : ℕ → ℝ := fun k => maxRatio z (x k) with hbdef
  have ha_le : ∀ k, a k • z ≤ x k := fun k => minRatio_smul_le hz (x k)
  have hle_b : ∀ k, x k ≤ b k • z := fun k => le_maxRatio_smul hz (x k)
  have ha_pos : ∀ k, 0 < a k := fun k => by
    obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun i => x k i / z i)
    change minRatio z (x k) > 0
    unfold minRatio
    rw [hi]
    exact div_pos (hxpos k i) (hz i)
  have ha_mono : Monotone a := by
    refine monotone_nat_of_le_succ fun k => ?_
    apply le_minRatio hz
    rw [hxsucc k]
    have h1 := hH.smul_le (ha_pos k).le hz0 (ha_le k)
    rw [hHz, smul_smul] at h1
    have h2 := smul_le_smul_of_nonneg_left h1 (inv_nonneg.2 hρpos.le)
    rwa [smul_smul, mul_comm (a k) ρ, ← mul_assoc, inv_mul_cancel₀ hρpos.ne', one_mul] at h2
  have hb_anti : Antitone b := by
    refine antitone_nat_of_succ_le fun k => ?_
    apply maxRatio_le hz
    rw [hxsucc k]
    have hb0 : 0 ≤ b k := le_trans (ha_pos k).le (minRatio_le_maxRatio hz (x k))
    have h1 := hH.mono (hx0 k) (hle_b k)
    rw [hH.homogeneous z hz0 _ hb0, hHz, smul_smul] at h1
    have h2 := smul_le_smul_of_nonneg_left h1 (inv_nonneg.2 hρpos.le)
    rwa [smul_smul, mul_comm (b k) ρ, ← mul_assoc, inv_mul_cancel₀ hρpos.ne', one_mul] at h2
  have hab : ∀ k, a k ≤ b k := fun k => minRatio_le_maxRatio hz (x k)
  have ha_bdd : BddAbove (Set.range a) := ⟨b 0, by
    rintro _ ⟨k, rfl⟩; exact (hab k).trans (hb_anti (Nat.zero_le k))⟩
  have hb_bdd : BddBelow (Set.range b) := ⟨a 0, by
    rintro _ ⟨k, rfl⟩; exact (ha_mono (Nat.zero_le k)).trans (hab k)⟩
  set α := ⨆ k, a k with hα
  set β := ⨅ k, b k with hβ
  have ha_tend : Tendsto a atTop (𝓝 α) := tendsto_atTop_ciSup ha_mono ha_bdd
  have hb_tend : Tendsto b atTop (𝓝 β) := tendsto_atTop_ciInf hb_anti hb_bdd
  have ha_le_α : ∀ k, a k ≤ α := fun k => le_ciSup ha_bdd k
  have hβ_le_b : ∀ k, β ≤ b k := fun k => ciInf_le hb_bdd k
  have hαpos : 0 < α := lt_of_lt_of_le (ha_pos 0) (ha_le_α 0)
  -- a cluster point of the scaled iterates
  have hxmem : ∀ k, x k ∈ Set.Icc (a 0 • z) (b 0 • z) := fun k =>
    ⟨le_trans (smul_le_smul_of_nonneg_right (ha_mono (Nat.zero_le k)) hz0) (ha_le k),
      le_trans (hle_b k) (smul_le_smul_of_nonneg_right (hb_anti (Nat.zero_le k)) hz0)⟩
  obtain ⟨xbar, -, φ, hφ, hφlim⟩ := isCompact_Icc.tendsto_subseq hxmem
  have hxbar0 : 0 ≤ xbar := ge_of_tendsto' hφlim fun j => hx0 (φ j)
  -- `α • z ≤ xbar`
  have hαxbar : α • z ≤ xbar := fun i => by
    have hk : ∀ k, a k * z i ≤ xbar i := fun k => by
      have hev : ∀ᶠ j in atTop, a k * z i ≤ x (φ j) i := by
        filter_upwards [eventually_ge_atTop k] with j hj
        have := ha_le (φ j) i
        simp only [Pi.smul_apply, smul_eq_mul] at this
        exact le_trans (mul_le_mul_of_nonneg_right (ha_mono (hj.trans (hφ.id_le j))) (hz i).le)
          this
      exact ge_of_tendsto ((continuous_apply i).continuousAt.tendsto.comp hφlim) hev
    simp only [Pi.smul_apply, smul_eq_mul]
    exact le_of_tendsto' (ha_tend.mul_const (z i)) hk
  -- `xbar = α • z`, by primitivity
  have hxbar : xbar = α • z := by
    by_contra hne
    set d := xbar - α • z with hd
    have hd0 : 0 ≤ d := sub_nonneg.2 hαxbar
    have hdne : d ≠ 0 := fun h => hne (sub_eq_zero.1 h)
    obtain ⟨m, hm⟩ := hF.exists_iterate_shift_pos hC2 hc hd0 hdne
    have hGm := hH.iterate m
    set y := (ρ ^ m)⁻¹ • H^[m] xbar with hy
    have hαz0 : 0 ≤ α • z := smul_nonneg hαpos.le hz0
    have hy_gt : ∀ i, α * z i < y i := fun i => by
      have h1 := hGm.add_le hαz0 hd0 i
      rw [show α • z + d = xbar by rw [hd]; abel, hGm.homogeneous z hz0 α hαpos.le,
        hHmz m] at h1
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1
      have h2 := hm i
      simp only [hy, Pi.smul_apply, smul_eq_mul]
      have hρm : 0 < ρ ^ m := by positivity
      rw [lt_inv_mul_iff₀ hρm]
      nlinarith
    set t := minRatio z y with ht
    have htα : α < t := by
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i => y i / z i)
      change α < minRatio z y
      unfold minRatio
      rw [hi, lt_div_iff₀ (hz i)]
      exact hy_gt i
    have hyt : t • z ≤ y := minRatio_smul_le hz y
    set t' := (α + t) / 2 with ht'
    have hlim : Tendsto (fun j => x (φ j + m)) atTop (𝓝 y) := by
      have hc' : ContinuousWithinAt (fun v => (ρ ^ m)⁻¹ • H^[m] v) (Set.Ici 0) xbar :=
        ((continuousOn_iterate hHcont hH.nonneg m).const_smul ((ρ ^ m)⁻¹)) xbar hxbar0
      have := hc'.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hφlim, Eventually.of_forall
        fun j => hx0 (φ j)⟩)
      refine this.congr fun j => ?_
      simp only [Function.comp_apply, hxshift]
    have hev : ∀ᶠ j in atTop, ∀ i, t' * z i < x (φ j + m) i := by
      rw [eventually_all]
      intro i
      have hi : t' * z i < y i := by
        have := hyt i
        simp only [Pi.smul_apply, smul_eq_mul] at this
        have : t' * z i < t * z i := by
          apply mul_lt_mul_of_pos_right _ (hz i); rw [ht']; linarith
        linarith
      exact ((continuous_apply i).continuousAt.tendsto.comp hlim).eventually
        (lt_mem_nhds hi)
    obtain ⟨j, hj⟩ := hev.exists
    have h1 : t' ≤ a (φ j + m) := le_minRatio hz fun i => by
      simp only [Pi.smul_apply, smul_eq_mul]; exact (hj i).le
    have h2 := ha_le_α (φ j + m)
    have : α < t' := by rw [ht']; linarith
    linarith
  -- `β = α`
  have hβα : β = α := by
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_lt_add fun ε hε => ?_
      have hev : ∀ᶠ j in atTop, ∀ i, x (φ j) i < (α + ε / 2) * z i := by
        rw [eventually_all]
        intro i
        have hi : xbar i < (α + ε / 2) * z i := by
          rw [hxbar]
          simp only [Pi.smul_apply, smul_eq_mul]
          nlinarith [hz i]
        exact ((continuous_apply i).continuousAt.tendsto.comp hφlim).eventually
          (gt_mem_nhds hi)
      obtain ⟨j, hj⟩ := hev.exists
      have h1 : b (φ j) ≤ α + ε / 2 := maxRatio_le hz fun i => by
        simp only [Pi.smul_apply, smul_eq_mul]; exact (hj i).le
      linarith [hβ_le_b (φ j)]
    · exact ciSup_le fun k => le_ciInf fun k' =>
        (ha_mono (le_max_left k k')).trans ((hab _).trans (hb_anti (le_max_right k k')))
  -- the scaled iterates converge to `α • z`
  have hxlim : Tendsto x atTop (𝓝 (α • z)) := by
    rw [tendsto_pi_nhds]
    intro i
    have h1 : Tendsto (fun k => a k * z i) atTop (𝓝 (α * z i)) := ha_tend.mul_const (z i)
    have h2 : Tendsto (fun k => b k * z i) atTop (𝓝 (α * z i)) := by
      rw [← hβα]; exact hb_tend.mul_const (z i)
    simp only [Pi.smul_apply, smul_eq_mul]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le h1 h2 (fun k => ?_) (fun k => ?_)
    · have := ha_le k i; simpa using this
    · have := hle_b k i; simpa using this
  have hαz_ne : α • z ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    intro h
    have := congr_fun h i
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this
    exact (mul_pos hαpos (hz i)).ne' this
  have hnorm : Tendsto (fun k => l2Normalize (x k)) atTop (𝓝 (l2Normalize z)) := by
    rw [← l2Normalize_smul z hαpos]
    exact (continuousAt_l2Normalize hαz_ne).tendsto.comp hxlim
  rw [← tendsto_add_atTop_iff_nat 1]
  simp only [hiter]
  exact hnorm.comp (tendsto_add_atTop_nat 1)

/-- **Nonlinear Perron–Frobenius theorem for homogeneous concave maps.** Let `ι` be a finite set
with at least two elements, and `F` a map of `ι → ℝ` that maps the nonnegative cone into itself,
is positively homogeneous of degree one, concave and continuous on the cone, and satisfies
condition C2. Then `F z = μ • z` for some `z` with positive entries and `∑ i, z i ^ 2 = 1` and
some `μ > 0`; every eigenvector `w ≠ 0` of `F` in the cone, `F w = ν • w`, has `ν = μ` and
`w = t • z` for some `t > 0`; and for every `c > 0` and every `z₀` with positive entries, the
shifted normalized power iteration `z (k + 1) = (F (z k) + c • z k) / ‖F (z k) + c • z k‖₂`,
`z 0 = z₀`, converges to `z`.

Source: F. D. Sahneh, A. Vajdi, J. Melander and C. M. Scoglio, IEEE Transactions on Network
Science and Engineering 6 (2019), Theorem 4, which states it without the continuity hypothesis
and without the dimension hypothesis, and gives convergence from every nonzero start in the cone.
Its positive eigenvalue fails in dimension one, where `F = 0` satisfies every other
hypothesis. -/
theorem IsConcaveHomogeneous.nonlinear_perron_frobenius [Fintype ι] [DecidableEq ι]
    [Nontrivial ι] (hF : IsConcaveHomogeneous F) (hC2 : SatisfiesC2 F)
    (hcont : ContinuousOn F (Set.Ici 0)) :
    ∃ z : ι → ℝ, ∃ μ : ℝ, (∀ i, 0 < z i) ∧ ∑ i, z i ^ 2 = 1 ∧ F z = μ • z ∧ 0 < μ ∧
      (∀ (w : ι → ℝ) (ν : ℝ), 0 ≤ w → w ≠ 0 → F w = ν • w →
        ν = μ ∧ ∃ t : ℝ, 0 < t ∧ w = t • z) ∧
      ∀ c : ℝ, 0 < c → ∀ z₀ : ι → ℝ, (∀ i, 0 < z₀ i) →
        Tendsto (shiftedPowerIter F c z₀) atTop (𝓝 z) := by
  obtain ⟨w, hw, μ, hFw⟩ := hF.exists_pos_eigenvector hC2 hcont
  set s := ∑ i, w i ^ 2 with hs
  have hspos : 0 < s := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    exact lt_of_lt_of_le (pow_pos (hw i) 2)
      (Finset.single_le_sum (fun j _ => sq_nonneg (w j)) (Finset.mem_univ i))
  have hsq : 0 < √s := Real.sqrt_pos.2 hspos
  set z := (√s)⁻¹ • w with hzdef
  have hz : ∀ i, 0 < z i := fun i => by
    simp only [hzdef, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.2 hsq) (hw i)
  have hz1 : ∑ i, z i ^ 2 = 1 := by
    simp only [hzdef, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, ← hs, inv_pow,
      Real.sq_sqrt hspos.le]
    field_simp
  have hFz : F z = μ • z := by
    rw [hzdef, hF.homogeneous w (fun i => (hw i).le) _ (inv_pos.2 hsq).le, hFw, smul_comm]
  refine ⟨z, μ, hz, hz1, hFz, hF.eigenvalue_pos hC2 hz hFz, fun w' ν hw'0 hw'ne hFw' => ?_,
    fun c hc z₀ hz₀ => ?_⟩
  · have hw'pos := hF.pos_of_eigenvector hC2 hw'0 hw'ne hFw'
    exact hF.eq_smul_of_eigenvector hC2 hw'pos hz hFw' hFz
  · have h := tendsto_shiftedPowerIter hF hC2 hcont hz hFz hc hz₀
    have hn : l2Normalize z = z := by
      simp only [l2Normalize, hz1, Real.sqrt_one, inv_one, one_smul]
    rwa [hn] at h

end Convergence

end ConcavePerronFrobenius
