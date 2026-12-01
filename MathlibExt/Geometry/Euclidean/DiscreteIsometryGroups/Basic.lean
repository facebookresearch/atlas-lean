/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import MathlibExt.Geometry.Euclidean.AffineIsometryGroup

import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Discrete groups of Euclidean isometries: first properties

Let `E` be a real normed space, and give the group `E ≃ᵃⁱ[ℝ] E` of its affine isometries the
topology of `MathlibExt.Geometry.Euclidean.AffineIsometryGroup`. An affine isometry is
`x ↦ f 0 + A x` for a linear isometry `A`, its linear part. The translations, the linear parts and
the fixed point of a finite group are treated in any real normed space; the other results assume
that `E` is a finite-dimensional real inner product space.

* `AffineIsometryEquiv.constVAddHom`: the translations, as a homomorphism
  `Multiplicative E →* E ≃ᵃⁱ[ℝ] E`; `AffineIsometryEquiv.linearIsometryEquivHom`: the linear part,
  as a homomorphism `E ≃ᵃⁱ[ℝ] E →* E ≃ₗᵢ[ℝ] E`, whose kernel consists of the translations
  (`AffineIsometryEquiv.linearIsometryEquiv_eq_refl_iff`). Conjugating the translation by `v` by
  `f` gives the translation by `A v` (`AffineIsometryEquiv.mul_constVAdd_mul_inv`).
* `AffineIsometryEquiv.forall_ne_iff_exists_line`: an affine isometry has no fixed point if and
  only if it translates some line `t ↦ y + t • b`, `b ≠ 0`, along itself by `b`.
* `AffineIsometryEquiv.discreteTopology_zpowers`: the powers of an affine isometry without fixed
  points form a discrete group.
* `AffineIsometryEquiv.linearIsometryEquiv_apply_eq_of_constVAdd_mem`: in a discrete group `Γ`, if
  `χ ∈ Γ` has linear part `C` with `‖C - 1‖ < 1` (operator norm) and the translation by `c` lies
  in `Γ`, then `C c = c`.
* `LinearIsometryEquiv.range_sub_one_eq_orthogonal_ker`: for a linear isometry `A`, the range of
  `A - 1` is the orthogonal complement of the vectors fixed by `A`.
* `AffineIsometryEquiv.commute_of_commute_linearIsometryEquiv`: in a discrete group, two elements
  whose linear parts commute and are within `1` of the identity commute.
* `AffineIsometryEquiv.exists_forall_mem_apply_eq`: a finite group of affine isometries of a real
  normed space fixes a point, namely the centroid of an orbit.

That a group containing a discrete subgroup of finite index is discrete is Mathlib's
`Subgroup.discreteTopology_iff_of_finiteIndex`.

## References

* J. G. Ratcliffe, *Foundations of Hyperbolic Manifolds*, Graduate Texts in Mathematics 149,
  3rd ed., Springer, 2019, §5.4 (discrete Euclidean groups).
* Adapted from a Lean formalization by Tsutomu Okano (toskua).
-/

@[expose] public section

open Set Filter Topology

noncomputable section

namespace LinearIsometryEquiv

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector fixed by a linear isometric equivalence `A` is orthogonal to the range of `A - 1`. -/
theorem inner_sub_self_eq_zero (A : E ≃ₗᵢ[ℝ] E) {w : E} (hw : A w = w) (v : E) :
    inner ℝ w (A v - v) = 0 := by
  rw [inner_sub_right, ← hw, LinearIsometryEquiv.inner_map_map, hw, sub_self]

/-- For a linear isometric equivalence `A` of a finite-dimensional real inner product space, the
range of `A - 1` is the orthogonal complement of its kernel, the space of vectors fixed by `A`. -/
theorem range_sub_one_eq_orthogonal_ker [FiniteDimensional ℝ E] (A : E ≃ₗᵢ[ℝ] E) :
    LinearMap.range ((A : E →ₗ[ℝ] E) - 1) =
      (LinearMap.ker ((A : E →ₗ[ℝ] E) - 1))ᗮ := by
  have hle : LinearMap.range ((A : E →ₗ[ℝ] E) - 1) ≤
      (LinearMap.ker ((A : E →ₗ[ℝ] E) - 1))ᗮ := by
    rintro _ ⟨v, rfl⟩
    rw [Submodule.mem_orthogonal]
    intro w hw
    have hw' : A w = w := by
      have := LinearMap.mem_ker.1 hw
      simpa [sub_eq_zero] using this
    change inner ℝ w (A v - v) = 0
    exact inner_sub_self_eq_zero A hw' v
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have h1 := LinearMap.finrank_range_add_finrank_ker ((A : E →ₗ[ℝ] E) - 1)
  have h2 := Submodule.finrank_add_finrank_orthogonal
    (LinearMap.ker ((A : E →ₗ[ℝ] E) - 1))
  omega

end LinearIsometryEquiv

namespace AffineIsometryEquiv

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ### Translations and linear parts -/

variable (E) in
/-- The translations of `E`, as a group homomorphism to the group of affine isometries. -/
def constVAddHom : Multiplicative E →* E ≃ᵃⁱ[ℝ] E where
  toFun v := constVAdd ℝ E v.toAdd
  map_one' := by ext x; simp
  map_mul' v w := by
    ext x
    simp [add_assoc]

@[simp]
theorem constVAddHom_apply (v : Multiplicative E) :
    constVAddHom E v = constVAdd ℝ E v.toAdd :=
  rfl

theorem constVAddHom_injective : Function.Injective (constVAddHom E) := by
  intro v w h
  have := congrArg (fun f : E ≃ᵃⁱ[ℝ] E ↦ f 0) h
  simpa using this

variable (E) in
/-- The linear part of an affine isometry of `E`, as a group homomorphism. -/
def linearIsometryEquivHom : (E ≃ᵃⁱ[ℝ] E) →* E ≃ₗᵢ[ℝ] E where
  toFun f := f.linearIsometryEquiv
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem linearIsometryEquivHom_apply (f : E ≃ᵃⁱ[ℝ] E) :
    linearIsometryEquivHom E f = f.linearIsometryEquiv :=
  rfl

@[simp]
theorem linearIsometryEquiv_constVAdd (v : E) :
    (constVAdd ℝ E v).linearIsometryEquiv = LinearIsometryEquiv.refl ℝ E := by
  ext x
  have h := apply_eq_add (constVAdd ℝ E v) x
  simp only [coe_constVAdd, vadd_eq_add, add_zero] at h
  simpa using (add_left_cancel h).symm

/-- An affine isometry has trivial linear part if and only if it is a translation. -/
theorem linearIsometryEquiv_eq_refl_iff (f : E ≃ᵃⁱ[ℝ] E) :
    f.linearIsometryEquiv = LinearIsometryEquiv.refl ℝ E ↔ f = constVAdd ℝ E (f 0) := by
  constructor
  · intro h
    ext x
    rw [apply_eq_add f x, h]
    simp [add_comm]
  · intro h
    rw [h, linearIsometryEquiv_constVAdd]

/-- Conjugating the translation by `v` by an affine isometry `f` gives the translation by the image
of `v` under the linear part of `f`. -/
theorem mul_constVAdd_mul_inv (f : E ≃ᵃⁱ[ℝ] E) (v : E) :
    f * constVAdd ℝ E v * f⁻¹ = constVAdd ℝ E (f.linearIsometryEquiv v) := by
  ext x
  change f (v + f.symm x) = f.linearIsometryEquiv v + x
  have h := f.map_vadd (f.symm x) v
  rw [vadd_eq_add, vadd_eq_add, apply_symm_apply] at h
  exact h

/-- A finite group of affine isometries of a real normed space has a common fixed point. (The proof
takes the average of the orbit of `0`; this declaration does not say which point is fixed.) -/
theorem exists_forall_mem_apply_eq (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) [Finite Γ] :
    ∃ a : E, ∀ f ∈ Γ, f a = a := by
  classical
  have := Fintype.ofFinite Γ
  set S : E := ∑ g : Γ, (g : E ≃ᵃⁱ[ℝ] E) 0
  refine ⟨(Fintype.card Γ : ℝ)⁻¹ • S, fun f hf ↦ ?_⟩
  have hcard : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- Left multiplication by `f` permutes `Γ`.
  have hre : ∑ g : Γ, f ((g : E ≃ᵃⁱ[ℝ] E) 0) = S :=
    Fintype.sum_equiv (Equiv.mulLeft (⟨f, hf⟩ : Γ)) _ _ fun _ ↦ rfl
  have hsum : ∑ g : Γ, f ((g : E ≃ᵃⁱ[ℝ] E) 0) =
      Fintype.card Γ • f 0 + f.linearIsometryEquiv S := by
    rw [Finset.sum_congr rfl fun g _ ↦ apply_eq_add f _, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, map_sum]
  have key : S = Fintype.card Γ • f 0 + f.linearIsometryEquiv S := hre.symm.trans hsum
  rw [apply_eq_add f, map_smul]
  conv_rhs => rw [key]
  rw [smul_add, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hcard, one_smul]

end NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-! ### Fixed points and translated lines -/

/-- An affine isometry of a finite-dimensional real inner product space has no fixed point if and
only if it translates a line `t ↦ y + t • b`, with `b ≠ 0`, along itself by `b`. -/
theorem forall_ne_iff_exists_line [FiniteDimensional ℝ E] (f : E ≃ᵃⁱ[ℝ] E) :
    (∀ x, f x ≠ x) ↔ ∃ y b : E, b ≠ 0 ∧ ∀ t : ℝ, f (y + t • b) = y + (t + 1) • b := by
  set A := f.linearIsometryEquiv
  set K := LinearMap.ker ((A : E →ₗ[ℝ] E) - 1)
  constructor
  · intro hf
    -- Split `f 0 = b + w` with `A b = b` and `w` in the range of `A - 1`.
    obtain ⟨b, hb, w, hw, hsplit⟩ := Submodule.exists_add_mem_mem_orthogonal (K := K) (f 0)
    have hbA : A b = b := by
      have := LinearMap.mem_ker.1 hb
      simpa [sub_eq_zero] using this
    rw [← LinearIsometryEquiv.range_sub_one_eq_orthogonal_ker] at hw
    obtain ⟨u, hu⟩ := hw
    have hu' : A u - u = w := by simpa using hu
    refine ⟨-u, b, fun hb0 ↦ hf (-u) ?_, fun t ↦ ?_⟩
    · rw [apply_eq_add, hsplit, hb0, map_neg, zero_add]
      rw [← hu']
      abel
    · rw [apply_eq_add, map_add, map_neg, map_smul, hbA, hsplit, ← hu', add_smul, one_smul]
      abel
  · rintro ⟨y, b, hb, hline⟩ x hx
    have h1 := hline 1
    have h0 := hline 0
    rw [one_smul] at h1
    rw [zero_smul, add_zero, zero_add, one_smul] at h0
    have hy : f y = y + b := h0
    rw [apply_eq_add, map_add] at h1
    rw [apply_eq_add] at h0
    have hbA : A b = b := by
      calc A b = (f 0 + (A y + A b)) - (f 0 + A y) := by abel
        _ = (y + ((1 : ℝ) + 1) • b) - (y + b) := by rw [h1, h0]
        _ = b := by rw [add_smul, one_smul]; abel
    -- `f y - f x = A (y - x)`, and pair both sides with `b`.
    have hdiff : A (y - x) = y + b - x := by
      have hAy : A y = f y - f 0 := by rw [apply_eq_add f y]; abel
      have hAx : A x = f x - f 0 := by rw [apply_eq_add f x]; abel
      rw [map_sub, hAy, hAx, hy, hx]
      abel
    have hinner : inner ℝ b (A (y - x) - (y - x)) = 0 :=
      A.inner_sub_self_eq_zero hbA (y - x)
    rw [hdiff, show y + b - x - (y - x) = b by abel, real_inner_self_eq_norm_sq] at hinner
    exact hb (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 hinner))

/-- The powers of an affine isometry without fixed points of a finite-dimensional real inner product
space form a discrete group. -/
theorem discreteTopology_zpowers [FiniteDimensional ℝ E] {f : E ≃ᵃⁱ[ℝ] E} (hf : ∀ x, f x ≠ x) :
    DiscreteTopology (Subgroup.zpowers f) := by
  obtain ⟨y, b, hb, hline⟩ := (forall_ne_iff_exists_line f).1 hf
  have hpow (m : ℤ) (t : ℝ) : (f ^ m) (y + t • b) = y + (t + m) • b := by
    induction m using Int.induction_on generalizing t with
    | zero => simp
    | succ k ih =>
      rw [zpow_add_one, coe_mul, Function.comp_apply, hline, ih]
      push_cast
      ring_nf
    | pred k ih =>
      have h := ih (t - 1)
      rw [zpow_sub_one, coe_mul, Function.comp_apply]
      have hinv : f⁻¹ (y + t • b) = y + (t - 1) • b := by
        rw [coe_inv, symm_apply_eq, hline]
        ring_nf
      rw [hinv, h]
      push_cast
      ring_nf
  rw [discreteTopology_iff_finite_dist_le]
  intro x r
  have hfin : {m : ℤ | |(m : ℝ)| * ‖b‖ ≤ r + 2 * dist x y}.Finite := by
    have hb' : 0 < ‖b‖ := norm_pos_iff.2 hb
    refine (Set.finite_Icc (-⌈(r + 2 * dist x y) / ‖b‖⌉) ⌈(r + 2 * dist x y) / ‖b‖⌉).subset ?_
    intro m hm
    have hm' : |(m : ℝ)| ≤ (r + 2 * dist x y) / ‖b‖ := by
      rw [le_div_iff₀ hb']
      exact hm
    have := hm'.trans (Int.le_ceil _)
    rw [abs_le] at this
    constructor
    · exact_mod_cast (by linarith [this.1] : (-(⌈(r + 2 * dist x y) / ‖b‖⌉ : ℝ)) ≤ m)
    · exact_mod_cast this.2
  refine (hfin.image fun m ↦ f ^ m).subset ?_
  rintro g ⟨⟨m, rfl⟩, hg⟩
  refine ⟨m, ?_, rfl⟩
  change |(m : ℝ)| * ‖b‖ ≤ r + 2 * dist x y
  have hym : dist ((f ^ m) y) y = |(m : ℝ)| * ‖b‖ := by
    have := hpow m 0
    rw [zero_smul, add_zero, zero_add] at this
    rw [this, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  have hxy : dist ((f ^ m) x) ((f ^ m) y) = dist x y := (f ^ m).dist_map x y
  have h1 := dist_triangle ((f ^ m) y) ((f ^ m) x) y
  have h2 := dist_triangle ((f ^ m) x) x y
  rw [dist_comm ((f ^ m) y) ((f ^ m) x)] at h1
  simp only at hg
  linarith [dist_comm x y]

/-! ### Discrete groups -/

/-- In a finite-dimensional real inner product space, let `Γ` be a discrete group of affine
isometries and let `χ ∈ Γ` have linear part `C` with `‖C - 1‖ < 1`, for the operator norm. If the
translation by `c` lies in `Γ`, then `C c = c`. (The proof uses that the iterated commutators of `χ`
with this translation are the translations by `(C - 1)ᵐ c`, which tend to the identity; this is not
part of the statement.) -/
theorem linearIsometryEquiv_apply_eq_of_constVAdd_mem [FiniteDimensional ℝ E]
    (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E))
    [DiscreteTopology Γ] {χ : E ≃ᵃⁱ[ℝ] E} (hχ : χ ∈ Γ)
    (hC : ‖(χ.linearIsometryEquiv : E →L[ℝ] E) - 1‖ < 1) {c : E} (hc : constVAdd ℝ E c ∈ Γ) :
    χ.linearIsometryEquiv c = c := by
  set C := χ.linearIsometryEquiv with hCdef
  set T : E →L[ℝ] E := (C : E →L[ℝ] E) - 1
  have hinv (v : E) : (constVAdd ℝ E v)⁻¹ = constVAdd ℝ E (-v) := by
    have := map_inv (constVAddHom E) (Multiplicative.ofAdd v)
    simpa using this.symm
  -- The iterated commutators are translations in `Γ`.
  have hmem (m : ℕ) : constVAdd ℝ E ((T ^ m) c) ∈ Γ := by
    induction m with
    | zero => simpa using hc
    | succ k ih =>
      have h : χ * constVAdd ℝ E ((T ^ k) c) * χ⁻¹ * (constVAdd ℝ E ((T ^ k) c))⁻¹ =
          constVAdd ℝ E ((T ^ (k + 1)) c) := by
        rw [mul_constVAdd_mul_inv, hinv, ← hCdef]
        ext x
        simp only [coe_mul, Function.comp_apply, coe_constVAdd, vadd_eq_add, pow_succ',
          mul_apply_eq_comp, T, sub_apply, one_apply_eq_self, ContinuousLinearEquiv.coe_coe,
          LinearIsometryEquiv.coe_toContinuousLinearEquiv]
        abel
      rw [← h]
      exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hχ ih) (Γ.inv_mem hχ)) (Γ.inv_mem ih)
  -- They tend to the identity, so they are eventually trivial.
  have htend : Tendsto (fun m ↦ (⟨constVAdd ℝ E ((T ^ m) c), hmem m⟩ : Γ)) atTop (𝓝 1) := by
    rw [tendsto_subtype_rng, Subgroup.coe_one, tendsto_nhds_iff]
    intro x
    have hbound (m : ℕ) : ‖(T ^ m) c‖ ≤ ‖T‖ ^ m * ‖c‖ := by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
        exact (T.le_opNorm _).trans (by gcongr)
    have h0 : Tendsto (fun m ↦ (T ^ m) c) atTop (𝓝 0) := by
      refine squeeze_zero_norm hbound ?_
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg T) hC).mul_const ‖c‖
    change Tendsto (fun m ↦ (T ^ m) c + x) atTop (𝓝 x)
    simpa using h0.add_const x
  rw [nhds_discrete, tendsto_pure] at htend
  obtain ⟨m, hm⟩ := htend.exists
  have hm0 : (T ^ m) c = 0 := by
    have := congrArg (fun f : E ≃ᵃⁱ[ℝ] E ↦ f 0) (congrArg Subtype.val hm)
    simpa using this
  -- For an orthogonal map, `ker (C - 1)ᵐ = ker (C - 1)` for `m ≥ 1` (here `m = k + 1`); the
  -- exponent `0` is treated separately below.
  have hker (k : ℕ) {x : E} (hx : (T ^ (k + 1)) x = 0) : T x = 0 := by
    induction k generalizing x with
    | zero => simpa using hx
    | succ k ih =>
      refine ih ?_
      have hfix : C ((T ^ (k + 1)) x) = (T ^ (k + 1)) x := by
        have : T ((T ^ (k + 1)) x) = 0 := by rwa [← mul_apply_eq_comp, ← pow_succ']
        simpa [T, sub_eq_zero] using this
      have hrange : (T ^ (k + 1)) x = C ((T ^ k) x) - (T ^ k) x := by
        rw [pow_succ', mul_apply_eq_comp]
        simp [T]
      have := C.inner_sub_self_eq_zero hfix ((T ^ k) x)
      rw [← hrange, real_inner_self_eq_norm_sq] at this
      exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this)
  cases m with
  | zero =>
    simp only [pow_zero, one_apply_eq_self] at hm0
    simp [hm0]
  | succ k =>
    have := hker k hm0
    simpa [T, sub_eq_zero] using this

/-- In a finite-dimensional real inner product space, two elements of a discrete group of affine
isometries whose linear parts commute and are within `1` of the identity in operator norm commute.
-/
theorem commute_of_commute_linearIsometryEquiv [FiniteDimensional ℝ E]
    (Γ : Subgroup (E ≃ᵃⁱ[ℝ] E)) [DiscreteTopology Γ] {φ ψ : E ≃ᵃⁱ[ℝ] E} (hφ : φ ∈ Γ)
    (hψ : ψ ∈ Γ) (hA : ‖(φ.linearIsometryEquiv : E →L[ℝ] E) - 1‖ < 1)
    (hB : ‖(ψ.linearIsometryEquiv : E →L[ℝ] E) - 1‖ < 1)
    (hAB : Commute φ.linearIsometryEquiv ψ.linearIsometryEquiv) : Commute φ ψ := by
  set A := φ.linearIsometryEquiv
  set B := ψ.linearIsometryEquiv
  -- The commutator is the translation by `c = (A - 1) (ψ 0) - (B - 1) (φ 0)`.
  set c : E := (A (ψ 0) - ψ 0) - (B (φ 0) - φ 0)
  have hcomm : φ * ψ * φ⁻¹ * ψ⁻¹ = constVAdd ℝ E c := by
    have hlin : (φ * ψ * φ⁻¹ * ψ⁻¹).linearIsometryEquiv = LinearIsometryEquiv.refl ℝ E := by
      change A * B * A⁻¹ * B⁻¹ = 1
      rw [hAB.eq, mul_inv_cancel_right, mul_inv_cancel]
    rw [(linearIsometryEquiv_eq_refl_iff _).1 hlin]
    congr 1
    -- Evaluate at `ψ (φ 0)`.
    have h := apply_eq_add (φ * ψ * φ⁻¹ * ψ⁻¹) (ψ (φ 0))
    rw [hlin] at h
    change φ (ψ (φ.symm (ψ.symm (ψ (φ 0))))) = _ + ψ (φ 0) at h
    rw [symm_apply_apply, symm_apply_apply, apply_eq_add φ (ψ 0), apply_eq_add ψ (φ 0)] at h
    rw [show (φ * ψ * φ⁻¹ * ψ⁻¹) 0 = φ 0 + A (ψ 0) - (ψ 0 + B (φ 0)) by
      rw [eq_sub_iff_add_eq]; exact h.symm]
    simp only [c]
    abel
  have hcΓ : constVAdd ℝ E c ∈ Γ := by
    rw [← hcomm]
    exact Γ.mul_mem (Γ.mul_mem (Γ.mul_mem hφ hψ) (Γ.inv_mem hφ)) (Γ.inv_mem hψ)
  have hAc := linearIsometryEquiv_apply_eq_of_constVAdd_mem Γ hφ hA hcΓ
  have hBc := linearIsometryEquiv_apply_eq_of_constVAdd_mem Γ hψ hB hcΓ
  -- `c` is fixed by `A` and `B`, hence orthogonal to `c` itself.
  have hc0 : c = 0 := by
    have h1 := A.inner_sub_self_eq_zero hAc (ψ 0)
    have h2 := B.inner_sub_self_eq_zero hBc (φ 0)
    have : inner ℝ c c = 0 := by
      have e : inner ℝ c c = inner ℝ c (A (ψ 0) - ψ 0) - inner ℝ c (B (φ 0) - φ 0) :=
        inner_sub_right _ _ _
      rw [e, h1, h2, sub_self]
    rwa [real_inner_self_eq_norm_sq, pow_eq_zero_iff two_ne_zero, norm_eq_zero] at this
  rw [hc0, constVAdd_zero] at hcomm
  have : φ * ψ * φ⁻¹ * ψ⁻¹ = 1 := hcomm
  rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at this
  exact this

end AffineIsometryEquiv
