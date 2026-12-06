/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.RankinConvolutionContinuationGamma1
public import MathlibExt.NumberTheory.ModularForms.RankinPrimeBound
public import MathlibExt.NumberTheory.ModularForms.IrreducibilityWeightOne

/-!
# Rankin's bound for the mean square of Hecke eigenvalues

* `MetaMathlibExt.RankinBoundNebentypus.rankin_bound_of_hasNebentypus`: for a nonzero cuspidal
  Hecke eigenform of type `(k, ε)`, `∑_{p ∤ N} |a_p|² p^{-σ}` converges for `σ > k` and is at most
  `log (1/(σ - k)) + O(1)` as `σ` tends to `k` from above (Deligne–Serre, Proposition 5.1);
* `MetaMathlibExt.RankinBoundNebentypus.rankin511`: the hypothesis `Rankin511` of the
  Théorème 4.1 assembly holds.
-/

@[expose] public section
open UpperHalfPlane Filter MeasureTheory CongruenceSubgroup ModularFormClass
open scoped MatrixGroups Real Topology

namespace MetaMathlibExt.RankinBoundNebentypus

variable {N : ℕ} {k : ℤ}

/-- Let `ε` be a complex Dirichlet character modulo `N`. Then `ε(d)` has absolute value `1` for
`γ ∈ Γ₀(N)` with lower right entry `d`. -/
theorem norm_eps_eq_one (ε : DirichletCharacter ℂ N) {γ : SL(2, ℤ)} (hγ : γ ∈ Gamma0 N) :
    ‖ε ((γ 1 1 : ℤ) : ZMod N)‖ = 1 := by
  have hc : ((γ 1 0 : ℤ) : ZMod N) = 0 := (Gamma0_mem).1 hγ
  have hdet : ((γ 0 0 : ℤ) : ZMod N) * ((γ 1 1 : ℤ) : ZMod N) = 1 := by
    have h := congrArg (fun x : ℤ => (x : ZMod N)) (Matrix.SpecialLinearGroup.det_coe γ)
    rw [Matrix.det_fin_two] at h
    push_cast at h
    rw [hc, mul_zero, sub_zero] at h
    exact h
  have hu : IsUnit ((γ 1 1 : ℤ) : ZMod N) := IsUnit.of_mul_eq_one_right _ hdet
  have := DirichletCharacter.unit_norm_eq_one ε hu.unit
  rwa [IsUnit.unit_spec] at this

/-- A form of type `(k, ε)` has `f(z) conj(f(z)) yᵏ` invariant under `Γ₀(N)`. -/
theorem rankinInvariant_of_hasNebentypus {ε : DirichletCharacter ℂ N}
    {f : ModularForm (Gamma1 N) k} (hf : ModularForm.HasNebentypus ε f) {g : ℍ → ℂ}
    (hg : g = ⇑f) : RankinGamma1.RankinInvariant N k g g := by
  subst hg
  intro γ hγ z
  set D : ℂ := ((γ 1 0 : ℤ) : ℂ) * (z : ℂ) + ((γ 1 1 : ℤ) : ℂ) with hD
  set e : ℂ := ε ((γ 1 1 : ℤ) : ZMod N) with he'
  have hden : UpperHalfPlane.denom (Matrix.SpecialLinearGroup.toGL
      ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) γ)) (z : ℂ) = D := by
    simp [UpperHalfPlane.denom, hD]
  have hD0 : D ≠ 0 := hden ▸ UpperHalfPlane.denom_ne_zero _ z
  have hn0 : (Complex.normSq D : ℂ) ≠ 0 := by exact_mod_cast (Complex.normSq_pos.2 hD0).ne'
  have he : e * (starRingEnd ℂ) e = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_eps_eq_one ε hγ]; norm_num
  have hmul : D ^ k * (starRingEnd ℂ) D ^ k = (Complex.normSq D : ℂ) ^ k := by
    rw [← mul_zpow, Complex.mul_conj]
  rw [hf γ hγ z, ModularGroup.im_smul_eq_div_normSq, hden, ← hD, ← he', map_mul, map_mul,
    map_zpow₀, Complex.ofReal_div, div_zpow]
  have hnk : (Complex.normSq D : ℂ) ^ k ≠ 0 := zpow_ne_zero _ hn0
  rw [show e * (D ^ k * f z) *
      ((starRingEnd ℂ) e * ((starRingEnd ℂ) D ^ k * (starRingEnd ℂ) (f z))) *
      (((z.im : ℝ) : ℂ) ^ k / (Complex.normSq D : ℂ) ^ k) = (e * (starRingEnd ℂ) e) *
      (D ^ k * (starRingEnd ℂ) D ^ k) * (f z * (starRingEnd ℂ) (f z) * ((z.im : ℝ) : ℂ) ^ k) /
      (Complex.normSq D : ℂ) ^ k by ring, he, hmul, one_mul, mul_div_cancel_left₀ _ hnk]

/-- `L(χ₀, x)` for the principal character, at real `x > 1`, is a real number `≥ 1`. -/
theorem exists_LSeries_one_eq [NeZero N] {x : ℝ} (hx : 1 < x) :
    ∃ Z : ℝ, 1 ≤ Z ∧ LSeries (fun n => (1 : DirichletCharacter ℂ N) n) x = Z := by
  classical
  set r : ℕ → ℝ := fun n => if n = 0 then 0 else
    (if IsUnit ((n : ℕ) : ZMod N) then 1 else 0) * (n : ℝ) ^ (-x)
  have hr : ∀ n, LSeries.term (fun n => (1 : DirichletCharacter ℂ N) n) x n = (r n : ℂ) := by
    intro n
    rcases eq_or_ne n 0 with rfl | hn
    · simp [r]
    rw [LSeries.term_of_ne_zero hn]
    by_cases hu : IsUnit ((n : ℕ) : ZMod N)
    · simp only [r, hn, hu, ↓reduceIte, one_mul]
      rw [MulChar.one_apply hu, Real.rpow_neg (Nat.cast_nonneg n),
        Complex.ofReal_inv, Complex.ofReal_cpow (Nat.cast_nonneg n), one_div]
      norm_cast
    · simp only [r, hn, hu, ↓reduceIte, zero_mul, Complex.ofReal_zero]
      rw [MulChar.map_nonunit _ hu, zero_div]
  have hs : Summable r := by
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_)
      (Real.summable_nat_rpow.2 (by linarith : -x < -1))
    · simp only [r]; split_ifs <;> positivity
    · simp only [r]
      split_ifs
      · positivity
      · rw [one_mul]
      · rw [zero_mul]; positivity
  refine ⟨∑' n, r n, ?_, ?_⟩
  · have := hs.le_tsum 1 fun n _ => by simp only [r]; split_ifs <;> positivity
    simpa [r] using this
  · rw [LSeries, tsum_congr hr, Complex.ofReal_tsum]

variable [NeZero N]

/-- **The Rankin–Selberg bound.** For `N ≥ 1` and a cusp form `g` on `Γ₁(N)` of weight `k ≥ 1` with
`g ḡ yᵏ` invariant under `Γ₀(N)`, `∑ |c_n|² n^{-σ}` converges for `σ > k` and is at most
`C/(σ - k)` for `k < σ ≤ k + 1`. -/
theorem rankinSelberg_bound (hk : 1 ≤ k) (g : CuspForm (Gamma1 N) k)
    (hinv : RankinGamma1.RankinInvariant N k g g) :
    (∀ σ : ℝ, (k : ℝ) < σ → Summable fun n : ℕ => ‖qCoeff g n‖ ^ 2 * (n : ℝ) ^ (-σ)) ∧
    ∃ C : ℝ, ∀ σ : ℝ, (k : ℝ) < σ → σ ≤ k + 1 →
      ∑' n : ℕ, ‖qCoeff g n‖ ^ 2 * (n : ℝ) ^ (-σ) ≤ C / (σ - k) := by
  simp only [qCoeff]
  -- the terms, as complex numbers
  have hterm : ∀ (σ : ℝ) (n : ℕ), (qExpansion 1 g).coeff n *
      starRingEnd ℂ ((qExpansion 1 g).coeff n) * (n : ℂ) ^ (-(σ : ℂ)) =
      ((‖(qExpansion 1 g).coeff n‖ ^ 2 * (n : ℝ) ^ (-σ) : ℝ) : ℂ) := fun σ n => by
    rw [Complex.mul_conj', Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg n)]
    push_cast; rfl
  have hsum : ∀ σ : ℝ, (k : ℝ) < σ →
      Summable fun n : ℕ => ‖(qExpansion 1 g).coeff n‖ ^ 2 * (n : ℝ) ^ (-σ) := fun σ hσ => by
    obtain ⟨-, -, -, -, h⟩ := rankin_unfolding_identity (by omega) g g hinv
      (s := 2) (by norm_num)
    refine (h σ (by simpa using hσ)).congr fun n => ?_
    rw [hterm σ n, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  refine ⟨hsum, ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := RankinGamma1.rankin_convolution_continuation hk g g hinv
  set L := RankinGamma1.rankinConvolutionCont N k g g
  set Φ : ℂ → ℂ := fun s => (s - 1) * L s with hΦ
  obtain ⟨δ, hδ, hnear⟩ := Metric.tendsto_nhdsWithin_nhds.1 h3 1 one_pos
  have hcont : ContinuousOn (fun t : ℝ => Φ t) (Set.Icc (1 + δ / 2) 2) := fun t ht => by
    have ht1 : (t : ℂ) ≠ 1 := fun h => by
      have := congrArg Complex.re h; simp at this; linarith [ht.1]
    exact (((Complex.continuous_ofReal.continuousAt).sub continuousAt_const).mul
      ((h2 t ht1).continuousAt.comp Complex.continuous_ofReal.continuousAt)).continuousWithinAt
  obtain ⟨M₁, hM₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
  set M := max (‖((2 * π ^ 2 * (4 * π) ^ (k - 1) * N.totient /
    (N ^ 2 * ((k - 1).toNat).factorial) : ℝ) : ℂ) * RankinGamma1.rankinPetersson N k g g‖ + 1) M₁
  refine ⟨M, fun σ hσ hσ' => ?_⟩
  set t : ℝ := σ - k + 1 with ht
  have ht1 : 1 < t := by linarith
  have ht2 : t ≤ 2 := by linarith
  -- `‖Φ t‖ ≤ M`
  have hΦt : ‖Φ t‖ ≤ M := by
    rcases lt_or_ge t (1 + δ / 2) with h | h
    · have hd : dist (t : ℂ) 1 < δ := by
        rw [Complex.dist_eq, show (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) by push_cast; ring,
          Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      have hne : (t : ℂ) ∈ ({1}ᶜ : Set ℂ) := fun h' => by
        have := congrArg Complex.re h'; simp at this; linarith
      have h4 := hnear hne hd
      rw [dist_eq_norm] at h4
      refine le_trans ?_ (le_max_left _ _)
      have h5 := norm_le_norm_add_norm_sub' (Φ t) (((2 * π ^ 2 * (4 * π) ^ (k - 1) * N.totient /
        (N ^ 2 * ((k - 1).toNat).factorial) : ℝ) : ℂ) * RankinGamma1.rankinPetersson N k g g)
      linarith
    · exact (hM₁ t ⟨h, ht2⟩).trans (le_max_right _ _)
  -- `Φ t = (t - 1) Z S`
  obtain ⟨Z, hZ1, hZ⟩ := exists_LSeries_one_eq (N := N) (x := 2 * t) (by linarith)
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hw : (t : ℂ) + k - 1 ≠ 0 := fun h => by
    have := congrArg Complex.re h; simp at this; linarith
  have hL := h1 t (by simpa using ht1)
  rw [LSeries_eq_tsum_mul_cpow _ _ hw] at hL
  have hσc : (t : ℂ) + k - 1 = ((σ : ℝ) : ℂ) := by rw [ht]; push_cast; ring
  rw [hσc, tsum_congr (hterm σ), ← Complex.ofReal_tsum,
    show (2 : ℂ) * t = ((2 * t : ℝ) : ℂ) by push_cast; ring, hZ] at hL
  set S := ∑' n : ℕ, ‖(qExpansion 1 g).coeff n‖ ^ 2 * (n : ℝ) ^ (-σ)
  have hS0 : 0 ≤ S := tsum_nonneg fun n => by positivity
  have hnorm : ‖Φ t‖ = (t - 1) * (Z * S) := by
    simp only [hΦ, hL, norm_mul, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity : 0 ≤ Z * S)]
    rw [show (t : ℂ) - 1 = ((t - 1 : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [hnorm] at hΦt
  have hσk : σ - k = t - 1 := by rw [ht]; ring
  rw [hσk, le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hZ1) hS0) (by linarith : (0 : ℝ) ≤ t - 1)]

/-- A nonzero cusp form on `Γ₁(N)` has a nonzero `q`-coefficient of positive index. -/
theorem exists_qCoeff_ne_zero {k : ℤ} (g : CuspForm (Gamma1 N) k) (hg : (⇑g : ℍ → ℂ) ≠ 0) :
    ∃ n : ℕ, n ≠ 0 ∧ qCoeff g n ≠ 0 := by
  have h1 : (1 : ℝ) ∈ ((Gamma1 N : Subgroup SL(2, ℤ)) : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    rw [strictPeriods_Gamma1]; exact AddSubgroup.mem_zmultiples 1
  by_contra hall
  push Not at hall
  refine hg (funext fun z => ?_)
  have hc : ∀ n, (qExpansion 1 g).coeff n = 0 := fun n => by
    rcases eq_or_ne n 0 with rfl | hn
    · exact CuspFormClass.qExpansion_coeff_zero g one_pos h1
    · exact hall n hn
  rw [eq_qSeries_qExpansion g h1 z]
  simp [qSeries, hc]

/-- **Rankin's bound for the mean square of Hecke eigenvalues** (Deligne–Serre, Proposition 5.1).
Let `N ≥ 1`, `k ≥ 1`, let `ε` be a Dirichlet character mod `N`, and let `f ≠ 0` be a cusp form of
type `(k, ε)` on `Γ₀(N)` that is an eigenvector of the Hecke operators `T_p`, `p ∤ N`, with
eigenvalues `a_p`: its coefficients satisfy `c_{pn} + ε(p) p^{k-1} c_{n/p} = a_p c_n`. Then the
series `∑_{p ∤ N} |a_p|² p^{-σ}` over the primes not dividing `N` converges for every real `σ > k`,
and there is `C` with
$$\sum_{p \nmid N} |a_p|^2 p^{-\sigma} \le \log\bigl(1/(\sigma - k)\bigr) + C
  \qquad (k < \sigma \le k + 1).$$

The proof is the argument of the remark on the page of this proposition, which needs neither
primitive forms nor Landau's lemma: the Rankin–Selberg series `∑ |c_n|² n^{-σ}` has at most a
simple pole at `σ = k` (`RankinGamma1.rankin_convolution_continuation`, for the cusp form on
`Γ₁(N)` with `|f|² yᵏ` invariant under `Γ₀(N)`), and `RankinPrimeBound.prime_sum_bound` passes
from it to the primes through the relation `c_{mn} = c_m Λ(n)`, for a positive `m` with `c_m ≠ 0`
and every positive `n` coprime to `N`, with `Λ` multiplicative, and Rankin's local inequality.

Source: P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4)
7 (1974), 507–530, Proposition 5.1 and (5.1.1), p. 518, and Démonstration 5.2, pp. 518–519. -/
theorem rankin_bound_of_hasNebentypus {k : ℕ} (hk : 1 ≤ k) (ε : DirichletCharacter ℂ N)
    (f : ModularForm (Gamma1 N) (k : ℤ)) (hcusp : ∃ g : CuspForm (Gamma1 N) (k : ℤ), ⇑g = ⇑f)
    (hf0 : f ≠ 0) (hfε : ModularForm.HasNebentypus ε f) (a : ℕ → ℂ)
    (ha : ∀ p : ℕ, p.Prime → ¬p ∣ N → ∀ n, qCoeff f (p * n) + ε (p : ZMod N) * (p : ℂ) ^ (k - 1) *
      (if p ∣ n then qCoeff f (n / p) else 0) = a p * qCoeff f n) :
    (∀ σ : ℝ, (k : ℝ) < σ →
      Summable fun p : {p : ℕ // p.Prime ∧ ¬p ∣ N} ↦ ‖a p‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-σ)) ∧
    ∃ C : ℝ, ∀ σ : ℝ, (k : ℝ) < σ → σ ≤ k + 1 →
      ∑' p : {p : ℕ // p.Prime ∧ ¬p ∣ N}, ‖a p‖ ^ 2 * ((p : ℕ) : ℝ) ^ (-σ) ≤
        -Real.log (σ - k) + C := by
  obtain ⟨g, hg⟩ := hcusp
  obtain ⟨hsum, C, hC⟩ := rankinSelberg_bound (k := (k : ℤ)) (by exact_mod_cast hk) g
    (rankinInvariant_of_hasNebentypus hfε hg)
  rw [hg] at hsum hC
  push_cast at hsum hC
  have hb : ∀ p : ℕ, p.Prime → ¬p ∣ N →
      ‖ε (p : ZMod N) * (p : ℂ) ^ (k - 1)‖ = (p : ℝ) ^ (k - 1) := fun p hp hpN => by
    have hu : IsUnit ((p : ℕ) : ZMod N) :=
      (ZMod.isUnit_iff_coprime p N).2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
    have := DirichletCharacter.unit_norm_eq_one ε hu.unit
    rw [IsUnit.unit_spec] at this
    rw [norm_mul, this, one_mul, norm_pow, Complex.norm_natCast]
  obtain ⟨n₀, hn₀, hc₀⟩ := exists_qCoeff_ne_zero g fun h => hf0 (by
    ext z; rw [← hg]; exact congrFun h z)
  rw [hg] at hc₀
  exact RankinPrimeBound.prime_sum_bound hk (b := fun p => ε (p : ZMod N) * (p : ℂ) ^ (k - 1))
    (c := qCoeff f) ha hb hn₀ hc₀ hsum ⟨C, hC⟩

/-- `Rankin511` holds: Rankin's bound in weight one. For a nonzero cusp form `f` of type `(1, ε)` on
`Γ₀(N)`, for a Dirichlet character `ε` modulo `N`, that is an eigenvector of the `T_p`, `p ∤ N`,
with eigenvalues `a_p`, the series `∑_{p ∤ N} |a_p|² p^{-s}` converges for every real `s > 1`, and
there is `C` with `∑_{p ∤ N} |a_p|² p^{-s} ≤ log (1/(s - 1)) + C` for every `s > 1` near `1`. -/
theorem rankin511 : IrreducibilityWeightOne.Rankin511 := by
  intro N _ ε f hcusp hf0 hfε a ha
  obtain ⟨h1, C, hC⟩ := rankin_bound_of_hasNebentypus (k := 1) le_rfl ε f hcusp hf0 hfε a
    (fun p hp hpN n => by simpa using ha p hp hpN n)
  refine ⟨fun x hx => h1 x (by simpa using hx), C, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (1 : ℝ) < 2)] with x hx
  simpa using hC x (by simpa using hx.1) (by norm_num; linarith [hx.2])

end MetaMathlibExt.RankinBoundNebentypus
