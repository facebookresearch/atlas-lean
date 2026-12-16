/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.NumberTheory.ModularForms.AtkinLehnerSlash
public import Mathlib.NumberTheory.ModularForms.NormTrace
import Mathlib.Algebra.Field.ZMod

/-!
# Coset representatives for the trace from `Γ₀(pM)` to `Γ₀(M)`

Mathlib's trace `SlashInvariantForm.trace ℋ f` sums `f ∣ h⁻¹` over the left cosets `h 𝒢` of `ℋ`.
If `s i ∈ ℋ` meet each right coset `𝒢 h` exactly once, the trace is `∑ᵢ f ∣ s i`
(`SlashInvariantForm.coe_trace_eq_sum_slash`; for Mathlib's `CuspForm.trace`,
`CuspForm.coe_trace_eq_sum_slash`).

For a prime `p`, `M ≥ 1` and `N = pM`, with `L_j = !![1, 0; -M j, 1]` (`0 ≤ j < p`):

* if `p ∣ M`, the `L_j` are representatives of `Γ₀(N) \ Γ₀(M)`
  (`CuspForm.coe_trace_Gamma0_of_dvd_div`);
* if `p ∤ M`, so that `p a - M b = 1` for an Atkin–Lehner datum (`ModularForm.AtkinLehnerDatum`),
  the `L_j` and `δ = !![a, b; M, p]` are (`CuspForm.coe_trace_Gamma0_of_atkinLehnerDatum`).

For `γ ∈ Γ₀(M)` with top-left entry `x` and bottom-left entry `M c`, the bottom-left entry of
`L_j γ` is `M (c - j x)`. If `x` is prime to `p`, then `L_j γ ∈ Γ₀(N)` for `j ≡ c x⁻¹ (mod p)`. If
`p ∣ x`, which happens only when `p ∤ M`, then `δ γ ∈ Γ₀(N)`. The representatives lie in distinct
right cosets of `Γ₀(N)`: the bottom-left entries of `L_i L_j⁻¹`, `L_i δ⁻¹` and `δ L_j⁻¹` are
`M (j - i)`, `-M (i p + 1)` and `M (1 + p j)`, none divisible by `p M` (the first for `i ≠ j`).

## References

* S. V. Deo and A. Medvedovsky, *Newforms mod p in squarefree level with applications to
  Monsky's Hecke-stable filtration*, arXiv:1808.04588v2 (2018), §4, (4.1), p. 8: the trace from
  level `Nℓ` to level `N` as the sum of `f ∣ γ` over `Γ₀(Nℓ) \ Γ₀(N)`.
-/

@[expose] public section

set_option autoImplicit false

open Matrix CongruenceSubgroup ModularForm
open scoped MatrixGroups

namespace SlashInvariantForm

/-! ### The trace as a sum over explicit coset representatives -/

-- If the `s i ∈ ℋ` meet each right coset `𝒢 h`, `h ∈ ℋ`, exactly once, then the trace of `f` to
-- `ℋ` is `∑ᵢ f ∣ s i`.
theorem coe_trace_eq_sum_slash {𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsFiniteRelIndex ℋ]
    {F : Type*} [FunLike F UpperHalfPlane ℂ] {k : ℤ} [SlashInvariantFormClass F 𝒢 k] {ι : Type*}
    [Fintype ι] (s : ι → GL (Fin 2) ℝ) (hs : ∀ i, s i ∈ ℋ)
    (hinj : ∀ i j, s i * (s j)⁻¹ ∈ 𝒢 → i = j) (hsurj : ∀ h ∈ ℋ, ∃ i, s i * h ∈ 𝒢) (f : F) :
    ⇑(SlashInvariantForm.trace ℋ f) = ∑ i, ⇑f ∣[k] s i := by
  let : Fintype (↥ℋ ⧸ 𝒢.subgroupOf ℋ) := Fintype.ofFinite _
  rw [coe_trace]
  symm
  refine Fintype.sum_bijective (fun i => (QuotientGroup.mk ⟨(s i)⁻¹, inv_mem (hs i)⟩ :
    ℋ ⧸ 𝒢.subgroupOf ℋ)) ⟨fun i j hij => hinj i j ?_, fun q => ?_⟩ _ _ fun i => ?_
  · have h := QuotientGroup.eq.1 hij
    rw [Subgroup.mem_subgroupOf] at h
    simpa using h
  · obtain ⟨⟨h, hh⟩, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨i, hi⟩ := hsurj h hh
    exact ⟨i, QuotientGroup.eq.2 (by rw [Subgroup.mem_subgroupOf]; simpa using hi)⟩
  · have e := SlashInvariantForm.quotientFunc_mk (k := k) f
      (⟨(s i)⁻¹, inv_mem (hs i)⟩ : ℋ)
    simp only [inv_inv] at e
    exact e.symm

end SlashInvariantForm

namespace CuspForm

-- The same for Mathlib's trace of a cusp form, `CuspForm.trace`.
theorem coe_trace_eq_sum_slash {𝒢 ℋ : Subgroup (GL (Fin 2) ℝ)} [𝒢.IsFiniteRelIndex ℋ]
    {F : Type*} [FunLike F UpperHalfPlane ℂ] {k : ℤ} [CuspFormClass F 𝒢 k] {ι : Type*}
    [Fintype ι] (s : ι → GL (Fin 2) ℝ) (hs : ∀ i, s i ∈ ℋ)
    (hinj : ∀ i j, s i * (s j)⁻¹ ∈ 𝒢 → i = j) (hsurj : ∀ h ∈ ℋ, ∃ i, s i * h ∈ 𝒢) (f : F) :
    ⇑(CuspForm.trace ℋ f) = ∑ i, ⇑f ∣[k] s i := by
  rw [coe_trace, ← SlashInvariantForm.coe_trace ℋ f]
  exact SlashInvariantForm.coe_trace_eq_sum_slash s hs hinj hsurj f

-- The same for `Γ₀(N) ≤ Γ₀(M)` and representatives in `SL(2, ℤ)`.
private lemma coe_trace_Gamma0_eq_sum {M N : ℕ} [NeZero M] [NeZero N] {k : ℤ} {ι : Type*}
    [Fintype ι] (t : ι → SL(2, ℤ)) (ht : ∀ i, t i ∈ Gamma0 M)
    (hinj : ∀ i j, t i * (t j)⁻¹ ∈ Gamma0 N → i = j)
    (hsurj : ∀ γ ∈ Gamma0 M, ∃ i, t i * γ ∈ Gamma0 N) (g : CuspForm (Gamma0 N) k) :
    ⇑(CuspForm.trace (Subgroup.map (SpecialLinearGroup.mapGL ℝ) (Gamma0 M)) g) =
      ∑ i, ⇑g ∣[k] SpecialLinearGroup.mapGL ℝ (t i) :=
  coe_trace_eq_sum_slash _ (fun i => Subgroup.mem_map_of_mem _ (ht i))
    (fun i j h => hinj i j (by
      rwa [← map_inv, ← map_mul,
        Subgroup.mem_map_iff_mem SpecialLinearGroup.mapGL_injective] at h))
    (fun h hh => by
      obtain ⟨γ, hγ, rfl⟩ := Subgroup.mem_map.1 hh
      obtain ⟨i, hi⟩ := hsurj γ hγ
      exact ⟨i, by rw [← map_mul]; exact Subgroup.mem_map_of_mem _ hi⟩) g

/-! ### The representatives -/

-- `L_j = !![1, 0; -M j, 1]`.
private def lowerCosetSL (M : ℕ) {p : ℕ} (j : Fin p) : SL(2, ℤ) :=
  ⟨!![1, 0; -((M : ℤ) * (j : ℕ)), 1], by simp [det_fin_two_of]⟩

-- `δ = !![a, b; M, p]` for an Atkin–Lehner datum, `p a - M b = 1`.
private def alCosetSL {N p : ℕ} (W : AtkinLehnerDatum N p) : SL(2, ℤ) :=
  ⟨!![W.a, W.b; (W.R : ℤ), (p : ℤ)], by rw [det_fin_two_of]; linear_combination W.bezout⟩

private lemma coe_lowerCosetSL (M : ℕ) {p : ℕ} (j : Fin p) :
    ((lowerCosetSL M j : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 0; -((M : ℤ) * (j : ℕ)), 1] := rfl

private lemma coe_alCosetSL {N p : ℕ} (W : AtkinLehnerDatum N p) :
    ((alCosetSL W : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![W.a, W.b; (W.R : ℤ), (p : ℤ)] := rfl

private lemma lowerCosetSL_mem (M : ℕ) {p : ℕ} (j : Fin p) : lowerCosetSL M j ∈ Gamma0 M :=
  Gamma0_mem.2 (by rw [coe_lowerCosetSL]; simp)

private lemma alCosetSL_mem {N p : ℕ} (W : AtkinLehnerDatum N p) : alCosetSL W ∈ Gamma0 W.R :=
  Gamma0_mem.2 (by rw [coe_alCosetSL]; simp)

-- Distinct `L_i, L_j` lie in distinct right cosets of `Γ₀(pM)`.
private lemma eq_of_lowerCosetSL_mul_inv_mem {p M N : ℕ} (hM : M ≠ 0) (hN : N = p * M)
    {i j : Fin p} (h : lowerCosetSL M i * (lowerCosetSL M j)⁻¹ ∈ Gamma0 N) : i = j := by
  have : NeZero N := ⟨by rw [hN]; exact mul_ne_zero (Fin.pos i).ne' hM⟩
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have e : ((lowerCosetSL M i * (lowerCosetSL M j)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
      1 0 = ((j : ℕ) - (i : ℕ) : ℤ) * M := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_lowerCosetSL,
      coe_lowerCosetSL]
    simp [Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two_of]
    ring
  rw [e, hN, Nat.cast_mul] at h
  have hd := (mul_dvd_mul_iff_right (by exact_mod_cast hM : (M : ℤ) ≠ 0)).1 h
  have hlt : |((j : ℕ) - (i : ℕ) : ℤ)| < p := by
    rw [abs_sub_lt_iff]
    constructor <;> omega
  have h0 := Int.eq_zero_of_abs_lt_dvd hd hlt
  exact Fin.ext (by omega)

-- For a prime `p`, if the top-left entry `x` of `γ ∈ Γ₀(M)` is prime to `p`, then `L_j γ ∈ Γ₀(pM)`
-- for some `j`.
private lemma exists_lowerCosetSL_mul_mem {p M N : ℕ} (hp : p.Prime) [NeZero M]
    (hN : N = p * M) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 M)
    (hx : ¬ (p : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0) :
    ∃ j : Fin p, lowerCosetSL M j * γ ∈ Gamma0 N := by
  have hfact : Fact p.Prime := ⟨hp⟩
  have hp0 : NeZero p := ⟨hp.ne_zero⟩
  have hN0 : NeZero N := ⟨by rw [hN]; exact mul_ne_zero hp.ne_zero (NeZero.ne M)⟩
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hγ)
  have hx0 : (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod p) ≠ 0 := fun h =>
    hx ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h)
  obtain ⟨u, hu⟩ : ∃ u : ZMod p, u * (((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod p) = 1 := by
    exact ⟨(((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 : ℤ) : ZMod p)⁻¹,
      inv_mul_cancel₀ (G₀ := ZMod p) hx0⟩
  refine ⟨⟨((c : ZMod p) * u).val, ZMod.val_lt _⟩, ?_⟩
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  have e : ((lowerCosetSL M ⟨((c : ZMod p) * u).val, ZMod.val_lt _⟩ * γ : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℤ) 1 0 =
        M * (c - (((c : ZMod p) * u).val : ℤ) * (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, coe_lowerCosetSL]
    simp [Matrix.mul_apply, Fin.sum_univ_two, hc]
    ring
  rw [e, hN, Nat.cast_mul, mul_comm (p : ℤ)]
  refine mul_dvd_mul_left _ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 ?_)
  have key : ∀ x : ℤ, ∀ v : ZMod p, v * (x : ZMod p) = 1 →
      ((c - (((c : ZMod p) * v).val : ℤ) * x : ℤ) : ZMod p) = 0 := fun x v hv => by
    push_cast
    rw [ZMod.natCast_zmod_val, mul_assoc, hv, mul_one, sub_self]
  exact key _ u hu

-- For a prime `p`, `L_i δ⁻¹ ∉ Γ₀(N)` and `δ L_j⁻¹ ∉ Γ₀(N)`.
private lemma lowerCosetSL_mul_inv_alCosetSL_not_mem {N p : ℕ} [NeZero N] (hp : p.Prime)
    (W : AtkinLehnerDatum N p) (i : Fin p) :
    lowerCosetSL W.R i * (alCosetSL W)⁻¹ ∉ Gamma0 N := by
  intro h
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have hNZ : (N : ℤ) = p * W.R := by exact_mod_cast W.hM
  have hR : (W.R : ℤ) ≠ 0 := by
    have := NeZero.ne N
    rw [W.hM] at this
    exact_mod_cast right_ne_zero_of_mul this
  have e : ((lowerCosetSL W.R i * (alCosetSL W)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
      1 0 = -(W.R * ((i : ℕ) * p + 1 : ℤ)) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_lowerCosetSL,
      coe_alCosetSL]
    simp [Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two_of]
    ring
  rw [e, hNZ] at h
  obtain ⟨c, hc⟩ := h
  have h3 : -((i : ℕ) * p + 1 : ℤ) = p * c :=
    mul_left_cancel₀ hR (by linear_combination hc)
  have h4 : (p : ℤ) ∣ 1 := ⟨-c - (i : ℕ), by linear_combination -h3⟩
  exact hp.not_dvd_one (by exact_mod_cast h4)

private lemma alCosetSL_mul_inv_lowerCosetSL_not_mem {N p : ℕ} [NeZero N] (hp : p.Prime)
    (W : AtkinLehnerDatum N p) (j : Fin p) :
    alCosetSL W * (lowerCosetSL W.R j)⁻¹ ∉ Gamma0 N := by
  intro h
  rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  have hNZ : (N : ℤ) = p * W.R := by exact_mod_cast W.hM
  have hR : (W.R : ℤ) ≠ 0 := by
    have := NeZero.ne N
    rw [W.hM] at this
    exact_mod_cast right_ne_zero_of_mul this
  have e : ((alCosetSL W * (lowerCosetSL W.R j)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)
      1 0 = W.R * (1 + p * (j : ℕ)) := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv, coe_lowerCosetSL,
      coe_alCosetSL]
    simp [Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two_of]
    ring
  rw [e, hNZ] at h
  obtain ⟨c, hc⟩ := h
  have h3 : (1 + p * (j : ℕ) : ℤ) = p * c := mul_left_cancel₀ hR (by linear_combination hc)
  have h4 : (p : ℤ) ∣ 1 := ⟨c - (j : ℕ), by linear_combination h3⟩
  exact hp.not_dvd_one (by exact_mod_cast h4)

/-! ### The trace from `Γ₀(pM)` to `Γ₀(M)` -/

-- For a prime `p ∣ M` and `N = pM`, the trace from `Γ₀(N)` to `Γ₀(M)` is
-- `∑_{0 ≤ j < p} g ∣ !![1, 0; -M j, 1]`.
theorem coe_trace_Gamma0_of_dvd_div {p M N : ℕ} [NeZero N] [NeZero M] {k : ℤ} (hp : p.Prime)
    (hNM : N = p * M) (hpM : p ∣ M) (g : CuspForm (Gamma0 N) k) :
    ⇑(CuspForm.trace (Subgroup.map (SpecialLinearGroup.mapGL ℝ) (Gamma0 M)) g) =
      ∑ j : Fin p, ⇑g ∣[k] SpecialLinearGroup.mapGL ℝ
        (⟨!![1, 0; -((M : ℤ) * (j : ℕ)), 1], by simp [det_fin_two_of]⟩ : SL(2, ℤ)) := by
  refine coe_trace_Gamma0_eq_sum (fun j => lowerCosetSL M j) (fun j => lowerCosetSL_mem M j)
    (fun i j h => eq_of_lowerCosetSL_mul_inv_mem (NeZero.ne M) hNM h)
    (fun γ hγ => exists_lowerCosetSL_mul_mem hp hNM hγ fun hx => ?_) g
  have hdet := γ.2
  rw [det_fin_two] at hdet
  obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hγ)
  obtain ⟨m, rfl⟩ := hpM
  have h1 : (p : ℤ) ∣ 1 := by
    rw [← hdet, hc]
    push_cast
    exact dvd_sub (hx.mul_right _) ⟨(γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * m * c, by ring⟩
  exact hp.not_dvd_one (by exact_mod_cast h1)

-- For a prime `p` and an Atkin–Lehner datum `p a - M b = 1`, `N = pM`, the trace from `Γ₀(N)` to
-- `Γ₀(M)` is `∑_{0 ≤ j < p} g ∣ !![1, 0; -M j, 1] + g ∣ !![a, b; M, p]`.
theorem coe_trace_Gamma0_of_atkinLehnerDatum {p N : ℕ} [NeZero N] {k : ℤ} (hp : p.Prime)
    (W : AtkinLehnerDatum N p) [NeZero W.R] (g : CuspForm (Gamma0 N) k) :
    ⇑(CuspForm.trace (Subgroup.map (SpecialLinearGroup.mapGL ℝ) (Gamma0 W.R)) g) =
      ∑ j : Fin p, ⇑g ∣[k] SpecialLinearGroup.mapGL ℝ
          (⟨!![1, 0; -((W.R : ℤ) * (j : ℕ)), 1], by simp [det_fin_two_of]⟩ : SL(2, ℤ)) +
        ⇑g ∣[k] SpecialLinearGroup.mapGL ℝ (⟨!![W.a, W.b; (W.R : ℤ), (p : ℤ)], by
          rw [det_fin_two_of]; linear_combination W.bezout⟩ : SL(2, ℤ)) := by
  rw [coe_trace_Gamma0_eq_sum (fun o : Option (Fin p) => o.elim (alCosetSL W)
      (lowerCosetSL W.R)) ?_ ?_ ?_ g, Fintype.sum_option, add_comm]
  · rfl
  · rintro (_ | j)
    · exact alCosetSL_mem W
    · exact lowerCosetSL_mem W.R j
  · rintro (_ | i) (_ | j) h
    · rfl
    · exact (alCosetSL_mul_inv_lowerCosetSL_not_mem hp W j h).elim
    · exact (lowerCosetSL_mul_inv_alCosetSL_not_mem hp W i h).elim
    · exact congrArg some (eq_of_lowerCosetSL_mul_inv_mem (NeZero.ne _) W.hM h)
  · intro γ hγ
    by_cases hx : (p : ℤ) ∣ (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0
    · refine ⟨none, ?_⟩
      change alCosetSL W * γ ∈ Gamma0 N
      have hNZ : (N : ℤ) = p * W.R := by exact_mod_cast W.hM
      rw [Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd, hNZ]
      obtain ⟨c, hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (Gamma0_mem.1 hγ)
      obtain ⟨x, hx⟩ := hx
      exact ⟨x + c, by
        rw [Matrix.SpecialLinearGroup.coe_mul, coe_alCosetSL]
        simp [Matrix.mul_apply, Fin.sum_univ_two, hc, hx]
        ring⟩
    · obtain ⟨j, hj⟩ := exists_lowerCosetSL_mul_mem hp W.hM hγ hx
      exact ⟨some j, hj⟩

end CuspForm

end
