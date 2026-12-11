/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import PhyslibExt.Chemistry.AngularMomentumRotorHydrogen

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module

/-!
# One-magnon states of the periodic Heisenberg chain

## i. Overview

The polarized and one-magnon eigenstates of the periodic spin-half Hamiltonian, an
orthonormal plane-wave basis of the one-flip subspace, and the ground energy for `A > 0`.

## ii. Key results

- `PhyslibExt.Physics.one_magnon_states`: polarized and one-magnon eigenstates, an orthonormal
  basis of the one-flip subspace, the ferromagnetic ground energy, and the quadratic dispersion.

## iii. References

R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume III, New Millennium Edition, Section 15-1, especially Eq. (15.6) and the spin-wave
dispersion, https://www.feynmanlectures.caltech.edu/III_15.html#Ch15-S1.
-/

public section

open scoped BigOperators Topology

namespace WantedExt.Physics

private lemma dispersion_bounds (Eg A k : ℝ) (hA : 0 ≤ A) :
    Eg ≤ Eg + 2 * A * (1 - Real.cos k) ∧
      Eg + 2 * A * (1 - Real.cos k) ≤ Eg + 4 * A := by
  have hcos := Real.cos_le_one k
  have hcos' := Real.neg_one_le_cos k
  constructor <;> nlinarith
private lemma dispersion_limit (A : ℝ) :
    Filter.Tendsto (fun k : ℝ => 2 * A * (1 - Real.cos k) / k ^ 2)
      (𝓝[≠] 0) (𝓝 A) := by
  have hhalf : Filter.Tendsto (fun k : ℝ => k / 2) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · simpa using
        ((Filter.tendsto_id : Filter.Tendsto (fun k : ℝ => k) (𝓝 0) (𝓝 0)).div_const 2).mono_left
          nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with k hk
      simpa using hk
  have hsin := Real.tendsto_sin_div_nhdsNE_zero.comp hhalf
  have h : Filter.Tendsto (fun k : ℝ => A * (Real.sin (k / 2) / (k / 2)) ^ 2)
      (𝓝[≠] 0) (𝓝 A) := by
    simpa using (tendsto_const_nhds (x := A)).mul (hsin.pow 2)
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk' : k ≠ 0 := hk
  have hc := Real.cos_two_mul_eq_one_sub (k / 2)
  have htwo : 2 * (k / 2) = k := by ring
  rw [htwo] at hc
  rw [hc]
  field_simp; ring
private lemma flip_config_injective (N : ℕ) [NeZero N] :
    Function.Injective (fun m : ZMod N => fun n => if n = m then (1 : Fin 2) else 0) := by
  intro m n h
  by_contra hmn
  have := congr_fun h m
  simp [hmn] at this
private lemma flip_coefficient (N : ℕ) [NeZero N]
    [DecidableEq (ZMod N → Fin 2)] (c : ZMod N → ℂ) (m : ZMod N) :
    (∑ n : ZMod N, c n • EuclideanSpace.single
      (fun j => if j = n then (1 : Fin 2) else 0) (1 : ℂ))
      (fun j => if j = m then (1 : Fin 2) else 0) = c m := by
  classical
  simp [Pi.single_apply, (flip_config_injective N).eq_iff]
private lemma invariant_span (N : ℕ) [NeZero N]
    (H : EuclideanSpace ℂ (ZMod N → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (ZMod N → Fin 2))
    (flip : ZMod N → EuclideanSpace ℂ (ZMod N → Fin 2)) (a b : ℂ)
    (hf : ∀ m, H (flip m) = a • flip m - b • (flip (m + 1) + flip (m - 1))) :
    ∀ v ∈ Submodule.span ℂ (Set.range flip),
      H v ∈ Submodule.span ℂ (Set.range flip) := by
  intro v hv
  induction hv using Submodule.span_induction with
  | mem x hx =>
      obtain ⟨m, rfl⟩ := hx
      rw [hf]
      exact Submodule.sub_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.add_mem _
          (Submodule.subset_span ⟨m + 1, rfl⟩) (Submodule.subset_span ⟨m - 1, rfl⟩)))
  | zero => simp
  | add x y hx hy ihx ihy => simpa using Submodule.add_mem _ ihx ihy
  | smul c x hx ih => simpa using Submodule.smul_mem _ c ih
private lemma wave_nonzero (N : ℕ) [NeZero N]
    [DecidableEq (ZMod N → Fin 2)] (k : ℝ) :
    ((Real.sqrt (N : ℝ) : ℂ)⁻¹) •
      (∑ m : ZMod N, Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) •
        EuclideanSpace.single (fun n => if n = m then (1 : Fin 2) else 0) (1 : ℂ)) ≠ 0 := by
  have hs : (Real.sqrt (N : ℝ) : ℂ)⁻¹ ≠ 0 := by
    simpa using Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  apply smul_ne_zero hs
  intro h
  have he := congrArg (fun v : EuclideanSpace ℂ (ZMod N → Fin 2) =>
    v (fun n => if n = (0 : ZMod N) then 1 else 0)) h
  rw [flip_coefficient] at he
  simp at he
private lemma normalized_fourier_span (N : ℕ) [NeZero N]
    (E : Type*) [AddCommGroup E] [Module ℂ E] (v : ZMod N → E) (c : ℂ) (hc : c ≠ 0) :
    Submodule.span ℂ (Set.range (fun k : ZMod N => c • ZMod.dft v (-k))) =
      Submodule.span ℂ (Set.range v) := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨k, rfl⟩
    apply Submodule.smul_mem
    rw [ZMod.dft_apply]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨m, rfl⟩
    have hj (j : ZMod N) : ZMod.dft v j ∈
        Submodule.span ℂ (Set.range (fun k : ZMod N => c • ZMod.dft v (-k))) := by
      have h := Submodule.smul_mem
        (Submodule.span ℂ (Set.range (fun k : ZMod N => c • ZMod.dft v (-k)))) c⁻¹
        (Submodule.subset_span (Set.mem_range_self (-j)))
      simpa [smul_smul, hc] using h
    have hsum : ZMod.dft (ZMod.dft v) (-m) ∈
        Submodule.span ℂ (Set.range (fun k : ZMod N => c • ZMod.dft v (-k))) := by
      rw [ZMod.dft_apply]
      exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hj j)
    have h := Submodule.smul_mem _ ((N : ℂ)⁻¹) hsum
    simpa [ZMod.dft_dft, smul_smul, NeZero.ne (N : ℂ)] using h
private lemma integer_momentum_phase (N : ℕ) [NeZero N] (q : ℤ) (m : ZMod N) :
    Complex.exp (Complex.I * ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ) *
      (m.val : ℂ)) = ZMod.stdAddChar (m * (q : ZMod N)) := by
  have hcast : (((m.val : ℤ) * q : ℤ) : ZMod N) = m * (q : ZMod N) := by simp
  rw [← hcast, ZMod.stdAddChar_coe]
  push_cast
  congr 1
  ring
private lemma char_conj (N : ℕ) [NeZero N] (x : ZMod N) :
    starRingEnd ℂ (ZMod.stdAddChar x) = ZMod.stdAddChar (-x) := by
  exact (AddChar.map_neg_eq_conj _ _).symm
private lemma normalized_fourier_orthonormal (N : ℕ) [NeZero N]
    (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : ZMod N → E) (hv : Orthonormal ℂ v) :
    Orthonormal ℂ (fun q : ZMod N => ((Real.sqrt (N : ℝ) : ℂ)⁻¹) •
      ∑ m : ZMod N, ZMod.stdAddChar (m * q) • v m) := by
  classical
  rw [orthonormal_iff_ite]
  intro p q
  simp only [inner_smul_left, inner_smul_right]
  have hi : inner ℂ (∑ m, ZMod.stdAddChar (m * p) • v m)
      (∑ m, ZMod.stdAddChar (m * q) • v m) =
      ∑ m, starRingEnd ℂ (ZMod.stdAddChar (m * p)) * ZMod.stdAddChar (m * q) := by
    simpa using hv.inner_sum (fun m => ZMod.stdAddChar (m * p))
      (fun m => ZMod.stdAddChar (m * q)) Finset.univ
  rw [hi]
  simp_rw [char_conj, ← AddChar.map_add_eq_mul, ← mul_neg, ← mul_add]
  rw [AddChar.sum_mulShift (-p + q) (ZMod.isPrimitive_stdAddChar N)]
  by_cases hpq : p = q
  · subst q
    simp only [neg_add_cancel, ite_eq_left, ZMod.card, map_inv₀, Complex.conj_ofReal]
    have hs : (Real.sqrt (N : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos N))
    have hsq : (Real.sqrt (N : ℝ) : ℂ) ^ 2 = (N : ℂ) := by
      exact_mod_cast Real.sq_sqrt (Nat.cast_nonneg N)
    field_simp
    simpa [pow_two] using hsq.symm
  · have hsub : -p + q ≠ 0 := by
      intro h
      exact hpq (neg_add_eq_zero.mp h)
    simp [hpq, hsub]
private lemma flip_orthonormal (N : ℕ) [NeZero N]
    [DecidableEq (ZMod N → Fin 2)] :
    Orthonormal ℂ (fun m : ZMod N => EuclideanSpace.single
      (fun n => if n = m then (1 : Fin 2) else 0) (1 : ℂ)) := by
  exact EuclideanSpace.orthonormal_single.comp _ (flip_config_injective N)
private lemma wave_span (N : ℕ) [NeZero N]
    [DecidableEq (ZMod N → Fin 2)] :
    Submodule.span ℂ (Set.range (fun q : ZMod N =>
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹) •
        ∑ m : ZMod N, Complex.exp
          (Complex.I * ((2 * Real.pi * (q.val : ℝ) / (N : ℝ)) : ℂ) * (m.val : ℂ)) •
            EuclideanSpace.single (fun n => if n = m then (1 : Fin 2) else 0) (1 : ℂ))) =
      Submodule.span ℂ (Set.range (fun m : ZMod N => EuclideanSpace.single
        (fun n => if n = m then (1 : Fin 2) else 0) (1 : ℂ))) := by
  have hphase (q m : ZMod N) := integer_momentum_phase N (q.val : ℤ) m
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hphase
  push_cast at hphase
  push_cast
  simp_rw [hphase]
  have hs : (Real.sqrt (N : ℝ) : ℂ)⁻¹ ≠ 0 := by
    simpa using Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr (NeZero.pos N))
  simpa [ZMod.dft_apply] using normalized_fourier_span N
    (EuclideanSpace ℂ (ZMod N → Fin 2))
    (fun m => EuclideanSpace.single (fun n => if n = m then (1 : Fin 2) else 0) (1 : ℂ))
    ((Real.sqrt (N : ℝ) : ℂ)⁻¹) hs
private lemma wave_orthonormal (N : ℕ) [NeZero N]
    [DecidableEq (ZMod N → Fin 2)] :
    Orthonormal ℂ (fun q : ZMod N => ((Real.sqrt (N : ℝ) : ℂ)⁻¹) •
      ∑ m : ZMod N, Complex.exp
        (Complex.I * ((2 * Real.pi * (q.val : ℝ) / (N : ℝ)) : ℂ) * (m.val : ℂ)) •
          EuclideanSpace.single (fun n => if n = m then (1 : Fin 2) else 0) (1 : ℂ)) := by
  have hphase (q m : ZMod N) := integer_momentum_phase N (q.val : ℤ) m
  simp only [Int.cast_natCast, ZMod.natCast_zmod_val] at hphase
  push_cast at hphase
  push_cast
  simp_rw [hphase]
  exact normalized_fourier_orthonormal N _ _ (flip_orthonormal N)
private lemma fourier_shift (N : ℕ) [NeZero N] (E : Type*)
    [AddCommGroup E] [Module ℂ E] (v : ZMod N → E) (q d : ZMod N) :
    (∑ m : ZMod N, ZMod.stdAddChar (m * q) • v (m + d)) =
      ZMod.stdAddChar (-d * q) • ∑ m : ZMod N, ZMod.stdAddChar (m * q) • v m := by
  simp only [Finset.smul_sum, smul_smul]
  apply Fintype.sum_equiv (Equiv.addRight d)
  intro m
  simp only [← AddChar.map_add_eq_mul]
  congr 2
  change m * q = -d * q + (m + d) * q
  ring
private lemma fourier_eigenvector (N : ℕ) [NeZero N] (E : Type*)
    [AddCommGroup E] [Module ℂ E] (H : E →ₗ[ℂ] E) (v : ZMod N → E) (a b : ℂ)
    (hv : ∀ m, H (v m) = a • v m - b • (v (m + 1) + v (m - 1))) (q : ZMod N) :
    H (∑ m : ZMod N, ZMod.stdAddChar (m * q) • v m) =
      (a - b * (ZMod.stdAddChar (-q) + ZMod.stdAddChar q)) •
        ∑ m : ZMod N, ZMod.stdAddChar (m * q) • v m := by
  simp only [map_sum, map_smul, hv]
  calc
    (∑ m : ZMod N, ZMod.stdAddChar (m * q) •
      (a • v m - b • (v (m + 1) + v (m - 1)))) =
      a • (∑ m, ZMod.stdAddChar (m * q) • v m) -
        b • ((∑ m, ZMod.stdAddChar (m * q) • v (m + 1)) +
          ∑ m, ZMod.stdAddChar (m * q) • v (m - 1)) := by
        simp only [smul_sub, smul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          Finset.smul_sum, smul_smul, mul_comm]
    _ = (a - b * (ZMod.stdAddChar (-q) + ZMod.stdAddChar q)) •
        ∑ m, ZMod.stdAddChar (m * q) • v m := by
      simp_rw [sub_eq_add_neg]
      rw [fourier_shift N E v q 1, fourier_shift N E v q (-1)]
      simp only [neg_mul, one_mul, neg_neg]
      module
private lemma momentum_character_cos (N : ℕ) [NeZero N] (q : ℤ) :
    ZMod.stdAddChar (-(q : ZMod N)) + ZMod.stdAddChar (q : ZMod N) =
      2 * ((Real.cos (2 * Real.pi * (q : ℝ) / (N : ℝ)) : ℝ) : ℂ) := by
  let k : ℝ := 2 * Real.pi * (q : ℝ) / (N : ℝ)
  have hp : ZMod.stdAddChar (q : ZMod N) = Complex.exp ((k : ℂ) * Complex.I) := by
    rw [ZMod.stdAddChar_coe]
    dsimp [k]
    push_cast
    congr 1
    ring
  have hm : ZMod.stdAddChar (-(q : ZMod N)) = Complex.exp (-(k : ℂ) * Complex.I) := by
    rw [← Int.cast_neg, ZMod.stdAddChar_coe]
    dsimp [k]
    push_cast
    congr 1
    ring
  change _ = 2 * ((Real.cos k : ℝ) : ℂ)
  rw [hp, hm, add_comm, Complex.ofReal_cos, Complex.two_cos]
private lemma plane_wave_eigenvector (N : ℕ) [NeZero N] (E : Type*)
    [AddCommGroup E] [Module ℂ E] (H : E →ₗ[ℂ] E) (v : ZMod N → E)
    (Eg A : ℝ) (hv : ∀ m, H (v m) = ((Eg + 2 * A : ℝ) : ℂ) • v m -
      (A : ℂ) • (v (m + 1) + v (m - 1))) (q : ℤ) (c : ℂ) :
    let k := 2 * Real.pi * (q : ℝ) / (N : ℝ)
    H (c • ∑ m : ZMod N, Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) • v m) =
      ((Eg + 2 * A * (1 - Real.cos k) : ℝ) : ℂ) •
        (c • ∑ m : ZMod N, Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) • v m) := by
  dsimp only
  have hw : (∑ m : ZMod N, Complex.exp (Complex.I *
      ((2 * Real.pi * (q : ℝ) / (N : ℝ) : ℝ) : ℂ) * (m.val : ℂ)) • v m) =
      ∑ m : ZMod N, ZMod.stdAddChar (m * (q : ZMod N)) • v m := by
    apply Finset.sum_congr rfl
    intro m _
    rw [integer_momentum_phase N q m]
  rw [hw]
  rw [map_smul, fourier_eigenvector N E H v _ _ hv, momentum_character_cos]
  have he : ((Eg + 2 * A : ℝ) : ℂ) - (A : ℂ) *
      (2 * ((Real.cos (2 * Real.pi * (q : ℝ) / (N : ℝ)) : ℝ) : ℂ)) =
      ((Eg + 2 * A * (1 - Real.cos (2 * Real.pi * (q : ℝ) / (N : ℝ))) : ℝ) : ℂ) := by
    push_cast
    ring
  rw [he]
  simp only [smul_smul, mul_comm]

private noncomputable def swapSpin (N : ℕ) [NeZero N] (n r : ZMod N) :
    EuclideanSpace ℂ (ZMod N → Fin 2) ≃ₗᵢ[ℂ] EuclideanSpace ℂ (ZMod N → Fin 2) :=
  LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ
    (Equiv.arrowCongr (Equiv.swap n r) (Equiv.refl (Fin 2)))
private lemma swapSpin_single (N : ℕ) [NeZero N]
    [DecidableEq (ZMod N → Fin 2)] (n r : ZMod N) (t : ZMod N → Fin 2) :
    swapSpin N n r (EuclideanSpace.single t 1) = EuclideanSpace.single
      (Function.update (Function.update t r (t n)) n (t r)) 1 := by
  rw [swapSpin, LinearIsometryEquiv.piLpCongrLeft_single]
  congr 1
  change (t ∘ ⇑(Equiv.swap n r)) = _
  exact Equiv.comp_swap_eq_update n r t
private lemma swapSpin_lower_bound (N : ℕ) [NeZero N] (n r : ZMod N)
    (v : EuclideanSpace ℂ (ZMod N → Fin 2)) :
    0 ≤ (inner ℂ v (v - swapSpin N n r v)).re := by
  have h := re_inner_le_norm (𝕜 := ℂ) v (swapSpin N n r v)
  simp only [LinearIsometryEquiv.norm_map] at h
  change (inner ℂ v (swapSpin N n r v)).re ≤ ‖v‖ * ‖v‖ at h
  have hs : (inner ℂ v v).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  rw [inner_sub_right, Complex.sub_re, hs]
  nlinarith
private lemma exchange_ground_energy (N : ℕ) [NeZero N]
    (H : EuclideanSpace ℂ (ZMod N → Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (ZMod N → Fin 2))
    (Eg A : ℝ) (hA : 0 < A)
    (hH : ∀ v, H v = (Eg : ℂ) • v + (A : ℂ) •
      ∑ n : ZMod N, (v - swapSpin N n (n + 1) v))
    (p : EuclideanSpace ℂ (ZMod N → Fin 2)) (hp : p ≠ 0) (hHp : H p = (Eg : ℂ) • p) :
    IsLeast {E : ℝ | ∃ v : EuclideanSpace ℂ (ZMod N → Fin 2),
      v ≠ 0 ∧ H v = (E : ℂ) • v} Eg := by
  refine ⟨⟨p, hp, hHp⟩, ?_⟩
  rintro E ⟨v, hv, hEv⟩
  have hnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hsum : 0 ≤ ∑ n : ZMod N, (inner ℂ v (v - swapSpin N n (n + 1) v)).re :=
    Finset.sum_nonneg fun n _ => swapSpin_lower_bound N n (n + 1) v
  have h := congrArg (fun w => (inner ℂ v w).re) hEv
  rw [hH] at h
  have hs : (inner ℂ v v).re = ‖v‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm
  simp only [inner_add_right, inner_smul_right, inner_sum, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, hs] at h
  have hreal : (∑ n : ZMod N, inner ℂ v (v - swapSpin N n (n + 1) v)).re =
      ∑ n : ZMod N, (inner ℂ v (v - swapSpin N n (n + 1) v)).re :=
    map_sum Complex.reAddGroupHom _ _
  rw [hreal] at h
  nlinarith [mul_nonneg hA.le hsum]
private lemma swapSpin_flip (N : ℕ) [NeZero N]
    [DecidableEq (ZMod N → Fin 2)] (n r m : ZMod N) :
    swapSpin N n r (EuclideanSpace.single (fun j => if j = m then (1 : Fin 2) else 0) 1) =
      EuclideanSpace.single (fun j => if j = Equiv.swap n r m then (1 : Fin 2) else 0) 1 := by
  rw [swapSpin, LinearIsometryEquiv.piLpCongrLeft_single]
  congr 1
  let e : ZMod N ≃ ZMod N := Equiv.swap n r
  funext j
  change (if e.symm j = m then (1 : Fin 2) else 0) = _
  simp only [Equiv.symm_apply_eq, e]
private noncomputable def flipState (N : ℕ) [NeZero N]
    [DecidableEq (ZMod N → Fin 2)] (m : ZMod N) :
    EuclideanSpace ℂ (ZMod N → Fin 2) :=
  EuclideanSpace.single (fun j => if j = m then (1 : Fin 2) else 0) 1
private lemma sum_exchange_flip (N : ℕ) [NeZero N]
    [DecidableEq (ZMod N → Fin 2)] (hN : 3 ≤ N) (m : ZMod N) :
    (∑ n : ZMod N, (flipState N m - swapSpin N n (n + 1) (flipState N m))) =
      (2 : ℂ) • flipState N m - (flipState N (m + 1) + flipState N (m - 1)) := by
  classical
  let : Fact (1 < N) := ⟨by omega⟩
  let flip := flipState N
  change (∑ n : ZMod N, (flip m - swapSpin N n (n + 1) (flip m))) =
    (2 : ℂ) • flip m - (flip (m + 1) + flip (m - 1))
  have hne : m ≠ m - 1 := by
    intro h
    have hx : (1 : ZMod N) = 0 := by
      calc
        1 = m - (m - 1) := by ring
        _ = m - m := by rw [← h]
        _ = 0 := sub_self m
    exact one_ne_zero hx
  have hs (n : ZMod N) : swapSpin N n (n + 1) (flip m) =
      if n = m then flip (m + 1) else if n = m - 1 then flip (m - 1) else flip m := by
    change swapSpin N n (n + 1) (EuclideanSpace.single _ _) = _
    rw [swapSpin_flip]
    change flip (Equiv.swap n (n + 1) m) = _
    rw [Equiv.swap_apply_def]
    have he : m = n + 1 ↔ n = m - 1 := by
      rw [eq_sub_iff_add_eq]
      exact eq_comm
    by_cases hm : n = m
    · subst n; simp
    · by_cases hn : n = m - 1
      · have he' : m = n + 1 := he.mpr hn
        simp only [ite_eq_right (Ne.symm hm), ite_eq_right hm, ite_eq_left hn, ite_eq_left he']
        exact congrArg flip hn
      · have he' : m ≠ n + 1 := fun h => hn (he.mp h)
        simp only [ite_eq_right (Ne.symm hm), ite_eq_right hm, ite_eq_right hn, ite_eq_right he']
  have hf (n : ZMod N) : flip m - swapSpin N n (n + 1) (flip m) =
      (if n = m then flip m - flip (m + 1) else 0) +
        (if n = m - 1 then flip m - flip (m - 1) else 0) := by
    rw [hs]
    by_cases hm : n = m
    · subst n; simp [hne]
    · by_cases hn : n = m - 1 <;> simp [hm, hn]
  simp_rw [hf]
  rw [Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  module

private lemma site_single (N : ℕ) [NeZero N]
    [DecidableEq (ZMod N → Fin 2)] (B : Matrix (Fin 2) (Fin 2) ℂ)
    (n : ZMod N) (t : ZMod N → Fin 2) :
    Matrix.toEuclideanLin (Matrix.of fun s u =>
      B (s n) (u n) * ∏ j ∈ Finset.univ.erase n, (if s j = u j then 1 else 0))
      (EuclideanSpace.single t 1) =
      ∑ a : Fin 2, B a (t n) • EuclideanSpace.single (Function.update t n a) 1 := by
  classical
  ext s
  have hm := congrFun (Matrix.mulVec_single_one
    (Matrix.of fun s u => B (s n) (u n) *
      ∏ j ∈ Finset.univ.erase n, (if s j = u j then (1 : ℂ) else 0)) t) s
  rw [Matrix.toLpLin_apply]
  change ((Matrix.of fun s u => B (s n) (u n) *
    ∏ j ∈ Finset.univ.erase n, (if s j = u j then (1 : ℂ) else 0)).mulVec
      (Pi.single t (1 : ℂ))) s = _
  rw [hm]
  simp only [Fin.sum_univ_two, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    smul_eq_mul]
  change B (s n) (t n) * (∏ j ∈ Finset.univ.erase n, if s j = t j then (1 : ℂ) else 0) =
    B 0 (t n) * (if s = Function.update t n 0 then 1 else 0) +
      B 1 (t n) * (if s = Function.update t n 1 then 1 else 0)
  have he : (∀ j ∈ Finset.univ.erase n, s j = t j) ↔
      s = Function.update t n (s n) := by
    constructor
    · intro h
      funext j
      by_cases hj : j = n
      · subst j; simp
      · simpa [Function.update_of_ne hj] using h j (by simp [hj])
    · intro h j hj
      have h' := congr_fun h j
      simpa [Function.update_of_ne (Finset.mem_erase.mp hj).1] using h'
  rw [Finset.prod_boole]
  simp only [he]
  rw [← Fin.sum_univ_two (fun a => B a (t n) * (if s = Function.update t n a then 1 else 0))]
  rw [Finset.sum_eq_single (s n)]
  · intro a _ ha
    have hne : s ≠ Function.update t n a := by
      intro h
      have h' := congr_fun h n
      have : s n = a := by simpa using h'
      exact ha this.symm
    simp [hne]
  · simp
private lemma bond_single (N : ℕ) [NeZero N]
    [DecidableEq (ZMod N → Fin 2)] (n r : ZMod N) (hnr : n ≠ r)
    (t : ZMod N → Fin 2) :
    let σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJx 2,
        PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJy 2,
        PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJz 2]
    let site : Matrix (Fin 2) (Fin 2) ℂ → ZMod N → Matrix (ZMod N → Fin 2) (ZMod N → Fin 2) ℂ :=
      fun B n => Matrix.of fun s t =>
        B (s n) (t n) * ∏ j ∈ Finset.univ.erase n, (if s j = t j then 1 else 0)
    Matrix.toEuclideanLin (∑ j : Fin 3, site (σ j) n * site (σ j) r)
      (EuclideanSpace.single t 1) =
      (2 : ℂ) • EuclideanSpace.single
        (Function.update (Function.update t n (t r)) r (t n)) 1 - EuclideanSpace.single t 1 := by
  classical
  dsimp only
  simp only [map_sum, LinearMap.sum_apply, Matrix.toLpLin_mul_same, LinearMap.comp_apply]
  simp_rw [site_single, map_sum, map_smul, site_single]
  simp only [Fin.sum_univ_three, Fin.sum_univ_two]
  generalize ht : t n = a
  generalize hr : t r = b
  fin_cases a <;> fin_cases b
  all_goals
    norm_num [PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJx,
      PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJy,
      PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJz,
      PauliMatrix.pauliMatrix, ht, hr, Function.update_of_ne hnr,
      Function.update_of_ne hnr.symm, smul_smul]
  all_goals
    have hid : Function.update (Function.update t r (t r)) n (t n) = t := by simp
    have hid' : Function.update (Function.update t n (t n)) r (t r) = t := by simp
    simp only [ht, hr] at hid hid'
    norm_num at hid hid'
  all_goals rw [Function.update_comm hnr]
  all_goals rw [hid]
  all_goals simp only [two_smul, sub_eq_add_neg]
  all_goals abel

private lemma hamiltonian_exchange (N : ℕ) [NeZero N]
    [DecidableEq (ZMod N → Fin 2)] (hN : 3 ≤ N) (A : ℝ) :
    let σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJx 2,
        PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJy 2,
        PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJz 2]
    let site : Matrix (Fin 2) (Fin 2) ℂ → ZMod N → Matrix (ZMod N → Fin 2) (ZMod N → Fin 2) ℂ :=
      fun B n => Matrix.of fun s t =>
        B (s n) (t n) * ∏ j ∈ Finset.univ.erase n, (if s j = t j then 1 else 0)
    let H := Matrix.toEuclideanLin
      ((-(A : ℂ) / 2) • ∑ n : ZMod N, ∑ j : Fin 3, site (σ j) n * site (σ j) (n + 1))
    H = ((-(N : ℝ) * A / 2 : ℝ) : ℂ) • LinearMap.id +
      (A : ℂ) • ∑ n : ZMod N,
        (LinearMap.id - (swapSpin N n (n + 1)).toLinearEquiv.toLinearMap) := by
  classical
  let : Fact (1 < N) := ⟨by omega⟩
  have hn (n : ZMod N) : n ≠ n + 1 := by
    intro h
    have hx : (1 : ZMod N) = 0 := by
      simpa only [add_sub_cancel_left, sub_self] using congrArg (fun x : ZMod N => x - n) h.symm
    exact one_ne_zero hx
  dsimp only
  apply (EuclideanSpace.basisFun (ZMod N → Fin 2) ℂ).toBasis.ext
  intro t
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe]
  rw [map_smul, LinearMap.smul_apply, map_sum, LinearMap.sum_apply]
  have hb (n : ZMod N) := bond_single N n (n + 1) (hn n) t
  dsimp only at hb
  simp_rw [hb]
  have hp (n : ZMod N) : swapSpin N n (n + 1) (EuclideanSpace.single t 1) =
      EuclideanSpace.single (Function.update (Function.update t n (t (n + 1)))
        (n + 1) (t n)) 1 := by
    rw [swapSpin_single, Function.update_comm (hn n).symm]
  simp_rw [← hp]
  simp only [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_const,
    Finset.card_univ, ZMod.card, ← Nat.cast_smul_eq_nsmul ℂ]
  push_cast
  module


/-- On a periodic ring of `N ≥ 3` spin-half sites, the Hamiltonian
`H = -(A / 2) ∑ n, σₙ · σₙ₊₁` has polarized energy `Eg = -N * A / 2`.
The Pauli matrices are the prerequisite spin-half matrices evaluated at `hbar = 2`.
The tensor product is represented in its orthonormal computational basis by the complex
Euclidean space on configurations `ZMod N → Fin 2`, with `0` spin up and `1` spin down.

The polarized product state is an eigenvector. The one-flip product states span an invariant
subspace, with site energy `Eg + 2 * A` and nearest-neighbour hopping term `-A`.
For every integer `q`, the normalized wave at `k = 2 * pi * q / N` is an eigenvector of energy
`Eg + 2 * A * (1 - cos k)`. Representatives `q = 0, ..., N - 1` give `N` distinct vectors
forming an orthonormal basis of the one-flip span. If `A > 0`, `Eg` is the least eigenvalue of
the full Hamiltonian and the one-magnon energies belong to `[Eg, Eg + 4 * A]`.
The quadratic refinement is the punctured limit of the dispersion function as real `k → 0`;
the allowed momenta for a fixed finite ring are discrete.

Source: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*,
Volume III, New Millennium Edition, Section 15-1, especially Eq. (15.6) and the spin-wave
dispersion, https://www.feynmanlectures.caltech.edu/III_15.html#Ch15-S1.
The source treats an infinite chain with the ground energy shifted to zero; this statement
uses periodic ends and restores the ground energy. -/
public theorem one_magnon_states (N : ℕ) (hN : 3 ≤ N) (A : ℝ) :
    letI : NeZero N := ⟨ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) hN)⟩
    letI : DecidableEq (ZMod N → Fin 2) := Classical.decEq _
    let Config := ZMod N → Fin 2
    let SpinSpace := EuclideanSpace ℂ Config
    let σ : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ :=
      ![PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJx 2,
        PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJy 2,
        PhyslibExt.Chemistry.AngularMomentumRotorHydrogen.spinHalfJz 2]
    let site : Matrix (Fin 2) (Fin 2) ℂ → ZMod N → Matrix Config Config ℂ :=
      fun B n => Matrix.of fun s t =>
        B (s n) (t n) * ∏ j ∈ Finset.univ.erase n, (if s j = t j then 1 else 0)
    let H : SpinSpace →ₗ[ℂ] SpinSpace :=
      Matrix.toEuclideanLin
        ((-(A : ℂ) / 2) • ∑ n : ZMod N, ∑ j : Fin 3, site (σ j) n * site (σ j) (n + 1))
    let polarized : SpinSpace := EuclideanSpace.single (fun _ => 0) 1
    let flip : ZMod N → SpinSpace :=
      fun m => EuclideanSpace.single (fun n => if n = m then 1 else 0) 1
    let W : Submodule ℂ SpinSpace := Submodule.span ℂ (Set.range flip)
    let Eg : ℝ := -(N : ℝ) * A / 2
    let energy : ℝ → ℝ := fun k => Eg + 2 * A * (1 - Real.cos k)
    let wave : ℝ → SpinSpace := fun k =>
      ((Real.sqrt (N : ℝ) : ℂ)⁻¹) •
        ∑ m : ZMod N, Complex.exp (Complex.I * (k : ℂ) * (m.val : ℂ)) • flip m
    let momentum : ZMod N → ℝ := fun q => 2 * Real.pi * (q.val : ℝ) / (N : ℝ)
    polarized ≠ 0 ∧ H polarized = (Eg : ℂ) • polarized ∧
    (∀ m : ZMod N,
      H (flip m) = ((Eg + 2 * A : ℝ) : ℂ) • flip m -
        (A : ℂ) • (flip (m + 1) + flip (m - 1))) ∧
    (∀ v ∈ W, H v ∈ W) ∧
    (∀ q : ℤ, let k := 2 * Real.pi * (q : ℝ) / (N : ℝ)
      wave k ≠ 0 ∧ H (wave k) = (energy k : ℂ) • wave k) ∧
    (Orthonormal ℂ (fun q : ZMod N => wave (momentum q)) ∧
      Submodule.span ℂ (Set.range (fun q : ZMod N => wave (momentum q))) = W ∧
      Function.Injective (fun q : ZMod N => wave (momentum q)) ∧
      Fintype.card (ZMod N) = N) ∧
    (0 < A →
      IsLeast {E : ℝ | ∃ v : SpinSpace, v ≠ 0 ∧ H v = (E : ℂ) • v} Eg ∧
      (∀ k : ℝ, Eg ≤ energy k ∧ energy k ≤ Eg + 4 * A) ∧
      Filter.Tendsto (fun k : ℝ => 2 * A * (1 - Real.cos k) / k ^ 2)
        (𝓝[≠] 0) (𝓝 A))
    := by
  classical
  let : NeZero N := ⟨ne_of_gt (lt_of_lt_of_le (by decide : 0 < 3) hN)⟩
  let : DecidableEq (ZMod N → Fin 2) := Classical.decEq _
  intro Config SpinSpace σ site H polarized flip W Eg energy wave momentum
  have hex : ∀ v : SpinSpace, H v = (Eg : ℂ) • v + (A : ℂ) •
      ∑ n : ZMod N, (v - swapSpin N n (n + 1) v) := by
    have he := hamiltonian_exchange N hN A
    change H = (Eg : ℂ) • LinearMap.id + (A : ℂ) •
      ∑ n : ZMod N, (LinearMap.id - (swapSpin N n (n + 1)).toLinearEquiv.toLinearMap) at he
    intro v
    have hv := congrArg (fun L : SpinSpace →ₗ[ℂ] SpinSpace => L v) he
    simpa only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
      LinearMap.sub_apply, LinearMap.id_apply, LinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toLinearEquiv] using hv
  have hp : polarized ≠ 0 := by
    intro h
    have he := congrArg (fun v : SpinSpace => v (fun _ => 0)) h
    simp [polarized] at he
  have hHp : H polarized = (Eg : ℂ) • polarized := by
    have hs (n : ZMod N) : swapSpin N n (n + 1) polarized = polarized := by
      change swapSpin N n (n + 1) (EuclideanSpace.single (fun _ => 0) 1) = _
      rw [swapSpin_single]
      simp [polarized]
    rw [hex]
    simp only [hs, sub_self, Finset.sum_const_zero, smul_zero, add_zero]
  have hf : ∀ m : ZMod N, H (flip m) = ((Eg + 2 * A : ℝ) : ℂ) • flip m -
      (A : ℂ) • (flip (m + 1) + flip (m - 1)) := by
    intro m
    rw [hex]
    have hs := sum_exchange_flip N hN m
    change (∑ n : ZMod N, (flip m - swapSpin N n (n + 1) (flip m))) =
      (2 : ℂ) • flip m - (flip (m + 1) + flip (m - 1)) at hs
    rw [hs]
    push_cast
    module
  have ho : Orthonormal ℂ (fun q : ZMod N => wave (momentum q)) := by
    dsimp [wave, momentum]
    push_cast
    simpa only [flip, Complex.ofReal_natCast] using wave_orthonormal N
  refine ⟨hp, hHp, hf, ?_, ?_, ⟨ho, ?_, ho.linearIndependent.injective, ZMod.card N⟩, ?_⟩
  · exact invariant_span N H flip _ _ hf
  · intro q k
    refine ⟨?_, ?_⟩
    · simpa only [wave, flip] using wave_nonzero N k
    · exact plane_wave_eigenvector N SpinSpace H flip Eg A hf q ((Real.sqrt (N : ℝ) : ℂ)⁻¹)
  · dsimp [wave, momentum, W, flip]
    push_cast
    simpa only [Complex.ofReal_natCast] using wave_span N
  · intro hA
    exact ⟨exchange_ground_energy N H Eg A hA hex polarized hp hHp,
      fun k => dispersion_bounds Eg A k hA.le, dispersion_limit A⟩



end WantedExt.Physics

namespace PhyslibExt.Physics

@[inherit_doc WantedExt.Physics.one_magnon_states]
public alias one_magnon_states := WantedExt.Physics.one_magnon_states

end PhyslibExt.Physics
