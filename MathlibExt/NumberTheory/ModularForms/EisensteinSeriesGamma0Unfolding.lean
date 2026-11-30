/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.StripUnfolding
public import MathlibExt.NumberTheory.ModularForms.EisensteinSeriesGamma0Convergence
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Unfolding against the Eisenstein series of `Γ₀(N)`

* `MetaMathlibExt.cosetToPair_bijective`: the normalized bottom row is a bijection from `Γ∞ \ Γ₀(N)`
  onto the pairs indexing `E_N(z, s)`;
* `MetaMathlibExt.eisensteinSeriesGamma0_eq_tsum_im_cpow`:
  `E_N(z, s) = ∑_{γ ∈ Γ∞ \ Γ₀(N)} Im(γ z)^s` for `Re s > 1`;
* `MetaMathlibExt.integral_gammaFundamentalSet_mul_eisensteinSeriesGamma0`: for `F` measurable and
  invariant under `Γ₀(N)` and `σ = Re s > 1` with `∫_strip |F| y^σ dμ < ∞`, `F E_N` is integrable on
  the fundamental set `D` and `∫_D F E_N dμ = ∫_strip F y^s dμ`.

## References

* H. Darmon, *Math 726: L-functions and modular forms*, McGill University, Fall 2011, Lecture 21
  (notes by B. Mirza).
-/

@[expose] public section

set_option autoImplicit false

open UpperHalfPlane MeasureTheory ModularGroup CongruenceSubgroup
open scoped MatrixGroups Modular Pointwise

namespace MetaMathlibExt

/-- The pair `p` or `-p`, with the sign chosen to make the first nonzero coordinate positive; it
fixes `(0, 0)`. -/
def normPair (p : ℤ × ℤ) : ℤ × ℤ := if 0 < p.1 ∨ (p.1 = 0 ∧ 0 < p.2) then p else -p

/-- `normPair` identifies `p` and `-p`, for `p ≠ 0`. -/
theorem normPair_neg {p : ℤ × ℤ} (hp : p ≠ (0, 0)) : normPair (-p) = normPair p := by
  obtain ⟨c, d⟩ := p
  simp only [normPair, Prod.fst_neg, Prod.snd_neg, neg_neg]
  have : c ≠ 0 ∨ d ≠ 0 := by
    by_contra h; push Not at h; exact hp (by rw [h.1, h.2])
  split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; omega)

/-- For nonzero `p` and `q`, `normPair p = normPair q` exactly when `p = ± q`. -/
theorem normPair_eq_iff {p q : ℤ × ℤ} (hp : p ≠ (0, 0)) (hq : q ≠ (0, 0)) :
    normPair p = normPair q ↔ p = q ∨ p = -q := by
  constructor
  · intro h
    obtain ⟨c, d⟩ := p; obtain ⟨c', d'⟩ := q
    simp only [normPair] at h
    split_ifs at h with h1 h2 h2 <;> simp only [Prod.mk.injEq, Prod.neg_mk, neg_inj] at h ⊢ <;>
      omega
  · rintro (rfl | rfl)
    · rfl
    · exact normPair_neg hq

/-- The bottom row of `g ∈ SL(2, ℤ)`. -/
def bottomRow (g : SL(2, ℤ)) : ℤ × ℤ := ((g : Matrix (Fin 2) (Fin 2) ℤ) 1 0, g 1 1)

/-- The bottom row of an element of `SL(2, ℤ)` is nonzero. -/
theorem bottomRow_ne_zero (g : SL(2, ℤ)) : bottomRow g ≠ (0, 0) := by
  intro h
  simp only [bottomRow, Prod.mk.injEq] at h
  apply Matrix.SpecialLinearGroup.row_ne_zero g 1
  ext j
  fin_cases j <;> simp [h.1, h.2]

/-- `Tⁿ g` has the bottom row of `g`. -/
theorem bottomRow_T_zpow_mul (n : ℤ) (g : SL(2, ℤ)) : bottomRow (T ^ n * g) = bottomRow g := by
  simp [bottomRow]

/-- `-g` has the bottom row of `g`, negated. -/
theorem bottomRow_neg (g : SL(2, ℤ)) : bottomRow (-g) = -bottomRow g := by
  simp [bottomRow]

/-- For `h ∈ Γ∞`, `h g` has the bottom row of `g` up to sign. -/
theorem bottomRow_mul_of_mem_GammaInf {h : SL(2, ℤ)} (hh : h ∈ GammaInf) (g : SL(2, ℤ)) :
    bottomRow (h * g) = bottomRow g ∨ bottomRow (h * g) = -bottomRow g := by
  obtain ⟨n, rfl | rfl⟩ := mem_GammaInf_iff.1 hh
  · left
    exact bottomRow_T_zpow_mul n g
  · right
    rw [neg_mul, bottomRow_neg, bottomRow_T_zpow_mul]

/-- If `g` and `h` have the same bottom row up to sign, then `g h⁻¹ ∈ Γ∞`. -/
theorem mul_inv_mem_GammaInf_of_bottomRow {g h : SL(2, ℤ)}
    (hgh : bottomRow g = bottomRow h ∨ bottomRow g = -bottomRow h) : g * h⁻¹ ∈ GammaInf := by
  rw [GammaInf, Gamma0_mem]
  change ((g * h⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0
  simp only [bottomRow, Prod.mk.injEq, Prod.neg_mk] at hgh
  simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv,
    Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.empty_val',
    Matrix.cons_val_fin_one]
  rcases hgh with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [h1, h2] <;> ring

/-- A coprime pair `(c, d)` with `N ∣ c`, normalized, indexes a term of `E_N`. -/
theorem normPair_mem_eisensteinPairs {N : ℕ} {c d : ℤ} (hN : (N : ℤ) ∣ c)
    (hcop : IsCoprime c d) : normPair (c, d) ∈ eisensteinPairs N := by
  by_cases hc : c = 0
  · subst hc
    rcases Int.isUnit_iff.1 (isCoprime_zero_left.1 hcop) with rfl | rfl
    · simp [normPair, eisensteinPairs]
    · simp [normPair, eisensteinPairs]
  · refine Set.mem_insert_of_mem _ ?_
    unfold normPair
    split_ifs with h
    · exact ⟨by simp only; omega, hN, hcop⟩
    · refine ⟨by simp only [Prod.fst_neg]; omega, by simpa using hN, ?_⟩
      simpa using hcop.neg_neg

/-- The normalized bottom row of an element of `Γ₀(N)` indexes a term of `E_N`. -/
theorem normPair_bottomRow_mem {N : ℕ} {g : SL(2, ℤ)} (hg : g ∈ Gamma0 N) :
    normPair (bottomRow g) ∈ eisensteinPairs N := by
  refine normPair_mem_eisensteinPairs ?_ (bottom_row_coprime g)
  rw [Gamma0_mem] at hg
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 hg

/-- The pairs indexing `E_N` are normalized. -/
theorem normPair_of_mem {N : ℕ} {p : ℤ × ℤ} (hp : p ∈ eisensteinPairs N) : normPair p = p := by
  rcases hp with rfl | ⟨hc, -, -⟩
  · simp [normPair]
  · simp [normPair, hc]

/-- `normPair p` is `p` or `-p`. -/
theorem normPair_eq_or (p : ℤ × ℤ) : normPair p = p ∨ normPair p = -p := by
  unfold normPair; split_ifs <;> simp

/-- `oggTerm z s` is invariant under the sign normalization `normPair`: its value at `normPair p` is
its value at `p`. -/
theorem oggTerm_normPair (z s : ℂ) (p : ℤ × ℤ) : oggTerm z s (normPair p) = oggTerm z s p := by
  rcases normPair_eq_or p with h | h <;> rw [h]
  exact oggTerm_neg z s p

/-- The bottom row, normalized, of a representative of a coset in `Γ∞ \ Γ₀(N)`. -/
noncomputable def cosetToPair (N : ℕ) (r : GammaInfCosets (Gamma0 N)) : eisensteinPairs N :=
  ⟨normPair (bottomRow (r.out : SL(2, ℤ))), normPair_bottomRow_mem (r.out : Gamma0 N).2⟩

/-- **The cosets of `Γ∞` in `Γ₀(N)` and the pairs of `E_N`.** The normalized bottom row is a
bijection from `Γ∞ \ Γ₀(N)` onto the pairs `(0, 1)` and `(c, d)` with `c > 0`, `N ∣ c` and
`gcd(c, d) = 1`.

Source: H. Darmon, *Math 726: L-functions and modular forms*, McGill University, Fall 2011, Lecture
21 (notes by B. Mirza): the bijection from `U \ SL₂(ℤ)`, `U` the upper unipotent matrices, onto the
coprime pairs, `(a, b; c, d) ↦ (c, d)`, for level one. -/
theorem cosetToPair_bijective (N : ℕ) : Function.Bijective (cosetToPair N) := by
  constructor
  · intro r r' h
    have h1 : normPair (bottomRow (r.out : SL(2, ℤ))) = normPair (bottomRow (r'.out : SL(2, ℤ))) :=
      congrArg Subtype.val h
    rw [normPair_eq_iff (bottomRow_ne_zero _) (bottomRow_ne_zero _)] at h1
    have hmem := mul_inv_mem_GammaInf_of_bottomRow h1
    rw [← Quotient.out_eq r, ← Quotient.out_eq r']
    refine (Quotient.sound (QuotientGroup.rightRel_apply.2 ?_)).symm
    rw [Subgroup.mem_subgroupOf]
    simpa using hmem
  · rintro ⟨p, hp⟩
    obtain ⟨g, hg, hrow⟩ : ∃ g : SL(2, ℤ), g ∈ Gamma0 N ∧ bottomRow g = p := by
      rcases hp with rfl | ⟨hc, hN, hcop⟩
      · exact ⟨1, (Gamma0 N).one_mem, by simp [bottomRow]⟩
      · obtain ⟨g, -, hg⟩ := bottom_row_surj (R := ℤ) (show ![p.1, p.2] ∈
          {cd : Fin 2 → ℤ | IsCoprime (cd 0) (cd 1)} from by simpa using hcop)
        have h10 : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = p.1 := by
          simpa using congrFun hg 0
        have h11 : (g : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = p.2 := by
          simpa using congrFun hg 1
        refine ⟨g, ?_, by simp [bottomRow, h10, h11]⟩
        rw [Gamma0_mem, h10]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 hN
    set r : GammaInfCosets (Gamma0 N) := ⟦⟨g, hg⟩⟧
    have hr : g * ((r.out : Gamma0 N) : SL(2, ℤ))⁻¹ ∈ GammaInf := by
      have := QuotientGroup.rightRel_apply.1 (Quotient.mk_out (s := QuotientGroup.rightRel
        (GammaInf.subgroupOf (Gamma0 N))) (⟨g, hg⟩ : Gamma0 N))
      rw [Subgroup.mem_subgroupOf] at this
      simpa using this
    refine ⟨r, Subtype.ext ?_⟩
    change normPair (bottomRow (r.out : SL(2, ℤ))) = p
    have hb := bottomRow_mul_of_mem_GammaInf hr ((r.out : Gamma0 N) : SL(2, ℤ))
    rw [inv_mul_cancel_right, hrow] at hb
    rw [← normPair_of_mem hp]
    rcases hb with hb | hb
    · rw [hb]
    · rw [show bottomRow ((r.out : Gamma0 N) : SL(2, ℤ)) = -p by rw [hb, neg_neg],
        normPair_neg (ne_zero_of_mem_eisensteinPairs hp)]

/-- For `z` in the upper half-plane, the formula `Im(g z)^s = |cz + d|^{-2s} Im(z)^s`, written as
`oggTerm z s` at the bottom row `(c, d)` of `g ∈ SL(2, ℤ)`. -/
theorem im_smul_cpow (g : SL(2, ℤ)) (z : ℍ) (s : ℂ) :
    (((g • z).im : ℝ) : ℂ) ^ s = oggTerm (z : ℂ) s (bottomRow g) := by
  have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) g)) (z : ℂ) =
      ((bottomRow g).1 : ℂ) * z + (bottomRow g).2 := by
    simp [UpperHalfPlane.denom, bottomRow]
  have hpos : 0 < Complex.normSq (((bottomRow g).1 : ℂ) * z + (bottomRow g).2) / (z : ℂ).im := by
    rw [← hden]
    exact div_pos (Complex.normSq_pos.2 (UpperHalfPlane.denom_ne_zero _ z)) z.im_pos
  rw [ModularGroup.im_smul_eq_div_normSq, hden, oggTerm]
  rw [show (z : ℍ).im / Complex.normSq (((bottomRow g).1 : ℂ) * z + (bottomRow g).2) =
    (Complex.normSq (((bottomRow g).1 : ℂ) * z + (bottomRow g).2) / (z : ℂ).im)⁻¹ by
      rw [inv_div]; rfl]
  rw [Complex.ofReal_inv, Complex.inv_cpow _ _ (by
    rw [Complex.arg_ofReal_of_nonneg hpos.le]; exact Real.pi_pos.ne), ← Complex.cpow_neg]

/-- **The Eisenstein series of `Γ₀(N)` as a sum over `Γ∞ \ Γ₀(N)`.** For `z` in the upper half-plane
and `Re s > 1`, `E_N(z, s) = ∑_{γ ∈ Γ∞ \ Γ₀(N)} Im(γ z)^s`, the sum over representatives of the
right cosets. -/
theorem eisensteinSeriesGamma0_eq_tsum_im_cpow (N : ℕ) (z : ℍ) {s : ℂ} (hs : 1 < s.re) :
    eisensteinSeriesGamma0 N z s =
      ∑' r : GammaInfCosets (Gamma0 N), ((((r.out : Gamma0 N) : SL(2, ℤ)) • z).im : ℂ) ^ s := by
  rw [eisensteinSeriesGamma0_eq_tsum_indicator N z.im_pos hs, ← tsum_subtype,
    ← (Equiv.ofBijective _ (cosetToPair_bijective N)).tsum_eq]
  refine tsum_congr fun r => ?_
  rw [im_smul_cpow]
  exact oggTerm_normPair _ _ _

/- `Γ∞ = {± Tⁿ}` is contained in `Γ₀(N)`. -/
private theorem GammaInf_le_Gamma0 (N : ℕ) : GammaInf ≤ Gamma0 N := fun g hg => by
  rw [GammaInf, Gamma0_mem] at hg
  change (g : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 at hg
  simp [Gamma0_mem, hg]

/-- For `w` in the upper half-plane, `‖Im(w)^s‖ = Im(w)^{Re s}`. -/
theorem enorm_im_cpow (w : ℍ) (s : ℂ) :
    ‖((w.im : ℝ) : ℂ) ^ s‖ₑ = ENNReal.ofReal (w.im ^ s.re) := by
  rw [← ofReal_norm, Complex.norm_cpow_eq_rpow_re_of_pos w.im_pos]

/-- `w ↦ Im(w)^s` is measurable on the upper half-plane. -/
theorem measurable_im_cpow (s : ℂ) : Measurable fun w : ℍ => ((w.im : ℝ) : ℂ) ^ s :=
  (Complex.continuous_ofReal.comp UpperHalfPlane.continuous_im).measurable.pow_const s

/-- `w ↦ Im(w)^σ` is measurable on the upper half-plane, as a function to `[0, ∞]`. -/
theorem measurable_ofReal_im_rpow (σ : ℝ) :
    Measurable fun w : ℍ => ENNReal.ofReal (w.im ^ σ) :=
  (UpperHalfPlane.continuous_im.measurable.pow_const σ).ennreal_ofReal

/- The term `F(z) Im(r z)^s` of the unfolded series. -/
private noncomputable def unfoldTerm (N : ℕ) (F : ℍ → ℂ) (s : ℂ) (r : GammaInfCosets (Gamma0 N))
    (z : ℍ) : ℂ :=
  F z * (((((r.out : Gamma0 N) : SL(2, ℤ)) • z).im : ℝ) : ℂ) ^ s

/-- **Unfolding against the Eisenstein series of `Γ₀(N)`.** Let `D = gammaFundamentalSet Γ₀(N)`, a
fundamental set for `Γ₀(N)` in the upper half-plane, with the hyperbolic measure `dμ = dx dy / y²`.
Let `F` be a measurable function on the upper half-plane with `F(γ z) = F(z)` for `γ ∈ Γ₀(N)`, and
let `s ∈ ℂ` with `σ = Re s > 1` be such that `∫_strip |F(z)| y^σ dμ < ∞`, the strip being
`0 ≤ re z < 1`. Then `F(z) E_N(z, s)` is integrable on `D`, and
`∫_D F(z) E_N(z, s) dμ = ∫_strip F(z) y^s dμ`.

The proof writes `E_N(z, s)` as `∑_{γ ∈ Γ∞ \ Γ₀(N)} Im(γ z)^s`
(`eisensteinSeriesGamma0_eq_tsum_im_cpow`), applies Tonelli's theorem to `|F(z)| Im(γ z)^σ`
(`ModularGroup.lintegral_gammaFundamentalSet_tsum_eq_strip`) for the integrability, and then
exchanges the sum and the integral, moves each term to `γ D`, integrates over the union of the
translates, and uses `1`-periodicity to equate that integral with the strip integral
(`ModularGroup.tiling_strip`).

Source: H. Darmon, *Math 726: L-functions and modular forms*, McGill University, Fall 2011, Lecture
21 (notes by B. Mirza): the unfolding of the integral over `SL₂(ℤ) \ ℍ` into the integral over
`U \ ℍ = {x + iy : 0 ≤ x ≤ 1, y > 0}` (formula (2)), for level one. -/
theorem integral_gammaFundamentalSet_mul_eisensteinSeriesGamma0 (N : ℕ) {F : ℍ → ℂ}
    (hFm : Measurable F) (hF : ∀ γ ∈ Gamma0 N, ∀ z, F (γ • z) = F z) {s : ℂ} (hs : 1 < s.re)
    (hint : ∫⁻ z in strip, ‖F z‖ₑ * ENNReal.ofReal (z.im ^ s.re) ≠ ⊤) :
    IntegrableOn (fun z : ℍ => F z * eisensteinSeriesGamma0 N z s)
        (gammaFundamentalSet (Gamma0 N)) ∧
      ∫ z in gammaFundamentalSet (Gamma0 N), F z * eisensteinSeriesGamma0 N z s =
        ∫ z in strip, F z * ((z.im : ℝ) : ℂ) ^ s := by
  have hΓ := GammaInf_le_Gamma0 N
  have hT : T ∈ Gamma0 N := hΓ (zpow_one T ▸ T_zpow_mem_GammaInf 1)
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = s.re := ⟨_, rfl⟩
  rw [← hσ] at hint
  -- the nonnegative unfolding
  have hD : ∫⁻ z in gammaFundamentalSet (Gamma0 N), ‖F z‖ₑ * ∑' r : GammaInfCosets (Gamma0 N),
      ENNReal.ofReal ((((r.out : Gamma0 N) : SL(2, ℤ)) • z).im ^ σ) =
      ∫⁻ z in strip, ‖F z‖ₑ * ENNReal.ofReal (z.im ^ σ) :=
    lintegral_gammaFundamentalSet_tsum_eq_strip (F := fun z => ‖F z‖ₑ)
      (G := fun z => ENNReal.ofReal (z.im ^ σ)) hΓ hFm.eNorm (measurable_ofReal_im_rpow σ)
      (fun γ hγ z => by simp only [hF γ hγ z]) (fun z => by simp only [im_T_smul])
  have hGnorm : ∀ r z, ‖unfoldTerm N F s r z‖ₑ = ‖F z‖ₑ *
      ENNReal.ofReal ((((r.out : Gamma0 N) : SL(2, ℤ)) • z).im ^ σ) := by
    intro r z
    rw [unfoldTerm, eNorm_mul, enorm_im_cpow, hσ]
  have hGmeas : ∀ r, Measurable (unfoldTerm N F s r) := fun r =>
    hFm.mul ((measurable_im_cpow s).comp (measurable_const_smul _))
  have hlin : ∫⁻ z in gammaFundamentalSet (Gamma0 N), ∑' r, ‖unfoldTerm N F s r z‖ₑ =
      ∫⁻ z in strip, ‖F z‖ₑ * ENNReal.ofReal (z.im ^ σ) := by
    simp_rw [hGnorm, ENNReal.tsum_mul_left]
    exact hD
  have hsum : ∑' r, ∫⁻ z in gammaFundamentalSet (Gamma0 N), ‖unfoldTerm N F s r z‖ₑ ≠ ⊤ := by
    rw [← lintegral_tsum fun r => (hGmeas r).eNorm.aemeasurable, hlin]
    exact hint
  have hEq : ∀ z : ℍ, F z * eisensteinSeriesGamma0 N z s = ∑' r, unfoldTerm N F s r z := by
    intro z
    rw [eisensteinSeriesGamma0_eq_tsum_im_cpow N z hs, ← tsum_mul_left]
    rfl
  have hEcont : Continuous fun z : ℍ => eisensteinSeriesGamma0 N z s :=
    (continuousOn_eisensteinSeriesGamma0 N hs).comp_continuous UpperHalfPlane.continuous_coe
      fun z => z.im_pos
  -- integrability on `D`
  have hintD : IntegrableOn (fun z : ℍ => F z * eisensteinSeriesGamma0 N z s)
      (gammaFundamentalSet (Gamma0 N)) := by
    refine ⟨(hFm.mul hEcont.measurable).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    refine lt_of_le_of_lt (lintegral_mono fun z => ?_) (lt_top_iff_ne_top.2 (hlin ▸ hint))
    rw [hEq z]
    exact eNorm_tsum_le_tsum_eNorm
  refine ⟨hintD, ?_⟩
  have hgmeas : Measurable fun w : ℍ => F w * ((w.im : ℝ) : ℂ) ^ s :=
    hFm.mul (measurable_im_cpow s)
  have hU : IntegrableOn (fun w : ℍ => F w * ((w.im : ℝ) : ℂ) ^ s)
      (translatesOfFundamentalSet (Gamma0 N)) := by
    refine ⟨hgmeas.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm, (tiling_strip hΓ).2.2.1
      (fun w => ‖F w * ((w.im : ℝ) : ℂ) ^ s‖ₑ) (fun z => by simp only [hF T hT, im_T_smul])]
    simp_rw [eNorm_mul, enorm_im_cpow, ← hσ]
    exact lt_top_iff_ne_top.2 hint
  have hmeas : ∀ r : GammaInfCosets (Gamma0 N), NullMeasurableSet
      (((r.out : Gamma0 N) : SL(2, ℤ)) • gammaFundamentalSet (Gamma0 N)) volume := by
    intro r
    rw [gammaFundamentalSet, Set.smul_set_iUnion]
    exact (MeasurableSet.iUnion fun q => by
      rw [smul_smul]; exact measurableSet_smul_fd _).nullMeasurableSet
  calc ∫ z in gammaFundamentalSet (Gamma0 N), F z * eisensteinSeriesGamma0 N z s
      = ∫ z in gammaFundamentalSet (Gamma0 N), ∑' r, unfoldTerm N F s r z := by
        simp_rw [hEq]
    _ = ∑' r, ∫ z in gammaFundamentalSet (Gamma0 N), unfoldTerm N F s r z :=
        integral_tsum (fun r => (hGmeas r).aestronglyMeasurable) hsum
    _ = ∑' r : GammaInfCosets (Gamma0 N), ∫ w in ((r.out : Gamma0 N) : SL(2, ℤ)) •
          gammaFundamentalSet (Gamma0 N), F w * ((w.im : ℝ) : ℂ) ^ s := by
        refine tsum_congr fun r => ?_
        rw [← Set.image_smul, (measurePreserving_smul _ volume).setIntegral_image_emb
          (Homeomorph.smul (((r.out : Gamma0 N) : SL(2, ℤ))) (α := ℍ)).measurableEmbedding]
        refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
        simp only [unfoldTerm, hF _ (r.out : Gamma0 N).2]
    _ = ∫ w in translatesOfFundamentalSet (Gamma0 N), F w * ((w.im : ℝ) : ℂ) ^ s :=
        (integral_iUnion_ae hmeas (pairwise_aedisjoint_translatesOfFundamentalSet hΓ) hU).symm
    _ = ∫ w in strip, F w * ((w.im : ℝ) : ℂ) ^ s :=
        (tiling_strip hΓ).2.2.2 _ fun z => by simp only [hF T hT, im_T_smul]

end MetaMathlibExt

end
