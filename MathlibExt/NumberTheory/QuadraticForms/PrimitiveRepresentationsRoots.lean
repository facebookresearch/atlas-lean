/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.UniqueReducedFormInClass
public import MathlibExt.NumberTheory.QuadraticForms.ReducedFormBounds
public import MathlibExt.NumberTheory.QuadraticForms.Genera

/-!
# Primitive representations by the reduced forms and square roots of the discriminant

For a fundamental discriminant `D < -4` and `n ≥ 1`, the primitive representations of `n` by the
Gauss-reduced forms of discriminant `D` number twice the `β ∈ [0, 2n)` with `β² ≡ D (mod 4n)`.

## Proof

Completing a primitive `(x, y)` to a matrix of `SL₂(ℤ)` turns `q` into `(n, β, γ)`, `β` unique
modulo `2n`; `(n, β, (β² - D)/4n)` lies in exactly one reduced class, and the proper automorphs of a
reduced form of fundamental discriminant `D < -4` are `±1`.
-/

@[expose] public section

namespace MetaMathlibExt

open BinaryQuadraticForm

open scoped MatrixGroups

open ModularGroup (T)

namespace PrimitiveRepresentationsRoots

-- The value `q(x, y)`.
private abbrev val (q : ℤ × ℤ × ℤ) (p : ℤ × ℤ) : ℤ :=
  q.1 * p.1 ^ 2 + q.2.1 * p.1 * p.2 + q.2.2 * p.2 ^ 2

-- A form with `a = c` and nonzero `x`, `y` takes the value `a` only if `|b| = a`.
private theorem abs_eq_of_eval_eq {a b : ℤ} (ha : 0 < a) (hb : |b| ≤ a) {x y : ℤ} (hx : x ≠ 0)
    (hy : y ≠ 0) (h : a * x ^ 2 + b * x * y + a * y ^ 2 = a) : |b| = a := by
  have hxy : 1 ≤ |x * y| := Int.one_le_abs (mul_ne_zero hx hy)
  have h1 : |b * x * y| ≤ a * |x * y| := by
    rw [mul_assoc, abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  have h2 : 2 * |x * y| ≤ x ^ 2 + y ^ 2 := by
    rw [abs_mul]; nlinarith [sq_nonneg (|x| - |y|), sq_abs x, sq_abs y]
  have h3 : a * |x * y| ≤ a := by nlinarith [neg_abs_le (b * x * y)]
  have h4 : |x * y| = 1 := le_antisymm (by nlinarith) hxy
  have h6 : b * x * y ≤ -a := by nlinarith
  have h7 : |b * x * y| = |b| := by rw [mul_assoc, abs_mul, h4, mul_one]
  exact le_antisymm hb (by linarith [neg_abs_le (b * x * y)])

-- A reduced primitive form of discriminant `< -4` with `a = c` has `b ≠ 0` and `|b| ≠ a`.
private theorem not_degenerate {a b c : ℤ} (hr : IsGaussReduced a b c)
    (hprim : Int.gcd (Int.gcd a b : ℤ) c = 1) (hD : discrim a b c < -4) (hac : a = c) :
    b ≠ 0 ∧ |b| ≠ a := by
  obtain ⟨ha, -, hba, -, hsign⟩ := hr
  subst hac
  constructor
  · rintro rfl
    have h1 : a ∣ ((Int.gcd (Int.gcd a 0 : ℤ) a : ℕ) : ℤ) :=
      Int.dvd_coe_gcd (Int.dvd_coe_gcd dvd_rfl (dvd_zero a)) dvd_rfl
    rw [hprim, Nat.cast_one] at h1
    obtain rfl := Int.eq_one_of_dvd_one ha.le h1
    norm_num [discrim] at hD
  · intro hb
    rw [abs_of_nonneg (hsign (Or.inr rfl))] at hb
    subst hb
    have h1 : b ∣ ((Int.gcd (Int.gcd b b : ℤ) b : ℕ) : ℤ) :=
      Int.dvd_coe_gcd (Int.dvd_coe_gcd dvd_rfl dvd_rfl) dvd_rfl
    rw [hprim, Nat.cast_one] at h1
    obtain rfl := Int.eq_one_of_dvd_one ha.le h1
    norm_num [discrim] at hD

-- The proper automorphs of a reduced primitive form of discriminant `< -4` are `±1`.
private theorem automorph {a b c : ℤ} (hr : IsGaussReduced a b c)
    (hprim : Int.gcd (Int.gcd a b : ℤ) c = 1) (hD : discrim a b c < -4) {γ : SL(2, ℤ)}
    (h : substitute (a, b, c) γ = (a, b, c)) : γ = 1 ∨ γ = -1 := by
  have hnd := not_degenerate hr hprim hD
  have hle : ∀ {m n : ℤ}, n ≠ 0 → c ≤ a * m ^ 2 + b * m * n + c * n ^ 2 :=
    fun hn => hr.le_eval_of_ne_zero hn
  obtain ⟨ha, hdisc, hba, hac, hsign⟩ := hr
  have hdet : γ 0 0 * γ 1 1 - γ 0 1 * γ 1 0 = 1 := by
    have := γ.det_coe; rwa [Matrix.det_fin_two] at this
  have e1 : a * γ 0 0 ^ 2 + b * γ 0 0 * γ 1 0 + c * γ 1 0 ^ 2 = a := congrArg Prod.fst h
  have e2 : 2 * a * γ 0 0 * γ 0 1 + b * (γ 0 0 * γ 1 1 + γ 0 1 * γ 1 0) +
      2 * c * γ 1 0 * γ 1 1 = b := congrArg (fun x => x.2.1) h
  have e3 : a * γ 0 1 ^ 2 + b * γ 0 1 * γ 1 1 + c * γ 1 1 ^ 2 = c := congrArg (fun x => x.2.2) h
  have key : (γ 0 0 = 1 ∧ γ 0 1 = 0 ∧ γ 1 0 = 0 ∧ γ 1 1 = 1) ∨
      (γ 0 0 = -1 ∧ γ 0 1 = 0 ∧ γ 1 0 = 0 ∧ γ 1 1 = -1) := by
    by_cases hg : γ 1 0 = 0
    · rw [hg] at hdet e2
      have hαδ : γ 0 0 * γ 1 1 = 1 := by simpa using hdet
      have hβ : γ 0 1 = 0 := by
        have : 2 * a * (γ 0 0 * γ 0 1) = 0 := by linear_combination e2 - b * hαδ
        rcases mul_eq_zero.1 this with h0 | h0
        · omega
        · rcases mul_eq_zero.1 h0 with h1 | h1
          · rw [h1] at hαδ; simp at hαδ
          · exact h1
      rcases Int.eq_one_or_neg_one_of_mul_eq_one' hαδ with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨h1, hβ, hg, h2⟩
      · exact Or.inr ⟨h1, hβ, hg, h2⟩
    · exfalso
      have hac' : a = c := le_antisymm hac (by linarith [hle (m := γ 0 0) hg])
      by_cases hα : γ 0 0 = 0
      · rw [hα] at hdet e2
        have hβg : γ 0 1 * γ 1 0 = -1 := by linarith
        by_cases hδ : γ 1 1 = 0
        · rw [hδ] at e2
          exact (hnd hac').1 (by nlinarith)
        · have hβ1 : |γ 0 1| = 1 := by
            have : |γ 0 1| * |γ 1 0| = 1 := by rw [← abs_mul, hβg]; simp
            exact Int.eq_one_of_mul_eq_one_right (abs_nonneg _) this
          have hβ2 : γ 0 1 ^ 2 = 1 := by rw [← sq_abs, hβ1]; norm_num
          have hq : (b * γ 0 1 + a * γ 1 1) * γ 1 1 = 0 := by
            rw [← hac'] at e3; linear_combination e3 - a * hβ2
          have hlin : a * γ 1 1 = -(b * γ 0 1) := by
            rcases mul_eq_zero.1 hq with h0 | h0
            exacts [by linarith, absurd h0 hδ]
          have hb1 : |b * γ 0 1| = |b| := by rw [abs_mul, hβ1, mul_one]
          have hab : a * |γ 1 1| = |b| := by
            rw [← hb1, ← abs_of_pos ha, ← abs_mul, hlin, abs_neg]
          have hδ1 : |γ 1 1| = 1 := by nlinarith [Int.one_le_abs hδ]
          rw [hδ1, mul_one] at hab
          exact (hnd hac').2 hab.symm
      · rw [← hac'] at e1
        exact (hnd hac').2 (abs_eq_of_eval_eq ha hba hα hg e1)
  rcases key with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;> [left; right] <;> ext i j <;>
    fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]

-- The form `(n, β, (β² - D)/4n)`.
private def formOf (n : ℕ) (D β : ℤ) : ℤ × ℤ × ℤ := (n, β, (β ^ 2 - D) / (4 * n))

private theorem formOf_discrim {n : ℕ} {D β : ℤ} (h : (4 * n : ℤ) ∣ β ^ 2 - D) :
    discrim (formOf n D β).1 (formOf n D β).2.1 (formOf n D β).2.2 = D := by
  simp only [formOf, discrim]; rw [Int.mul_ediv_cancel' h]; ring

private theorem exists_red {n : ℕ} {D β : ℤ} (hn : 0 < n) (hD : D < 0)
    (h : (4 * n : ℤ) ∣ β ^ 2 - D) :
    ∃! g : ℤ × ℤ × ℤ, ProperlyEquivalent (formOf n D β) g ∧ IsGaussReduced g.1 g.2.1 g.2.2 :=
  existsUnique_gaussReduced_properlyEquivalent _ (by simpa [formOf] using hn)
    (by rw [formOf_discrim h]; exact hD)

-- The reduced form of the class of `formOf n D β`.
private noncomputable def red (n : ℕ) (D β : ℤ) : ℤ × ℤ × ℤ :=
  Classical.epsilon fun g : ℤ × ℤ × ℤ =>
    ProperlyEquivalent (formOf n D β) g ∧ IsGaussReduced g.1 g.2.1 g.2.2

private theorem red_spec {n : ℕ} {D β : ℤ} (hn : 0 < n) (hD : D < 0) (h : (4 * n : ℤ) ∣ β ^ 2 - D) :
    ProperlyEquivalent (formOf n D β) (red n D β) ∧
      IsGaussReduced (red n D β).1 (red n D β).2.1 (red n D β).2.2 :=
  Classical.epsilon_spec (exists_red hn hD h).exists

private theorem eq_red {n : ℕ} {D β : ℤ} (hn : 0 < n) (hD : D < 0)
    (h : (4 * n : ℤ) ∣ β ^ 2 - D) {g : ℤ × ℤ × ℤ} (hg : ProperlyEquivalent (formOf n D β) g)
    (hr : IsGaussReduced g.1 g.2.1 g.2.2) : g = red n D β :=
  (exists_red hn hD h).unique ⟨hg, hr⟩ (red_spec hn hD h)

-- A matrix taking `formOf n D β` to its reduced form.
private noncomputable def gam (n : ℕ) (D β : ℤ) : SL(2, ℤ) :=
  Classical.epsilon fun γ : SL(2, ℤ) => red n D β = substitute (formOf n D β) γ

private theorem gam_spec {n : ℕ} {D β : ℤ} (hn : 0 < n) (hD : D < 0)
    (h : (4 * n : ℤ) ∣ β ^ 2 - D) : red n D β = substitute (formOf n D β) (gam n D β) :=
  Classical.epsilon_spec (red_spec hn hD h).1

private theorem formOf_eq {n : ℕ} {D β : ℤ} (hn : 0 < n) (hD : D < 0)
    (h : (4 * n : ℤ) ∣ β ^ 2 - D) :
    formOf n D β = substitute (red n D β) (gam n D β)⁻¹ := by
  rw [gam_spec hn hD h, substitute_mul, mul_inv_cancel, substitute_one]

-- The primitive representation of `n` by the reduced form attached to `β`.
private noncomputable def p₀ (n : ℕ) (D β : ℤ) : ℤ × ℤ :=
  ((gam n D β)⁻¹ 0 0, (gam n D β)⁻¹ 1 0)

private theorem substitute_neg (f : ℤ × ℤ × ℤ) (γ : SL(2, ℤ)) :
    substitute f (-γ) = substitute f γ := by
  simp only [substitute, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

private theorem substitute_T_fst (F : ℤ × ℤ × ℤ) (t : ℤ) :
    (substitute F (T ^ t)).1 = F.1 := by
  simp [substitute, ModularGroup.coe_T_zpow]

private theorem substitute_T_snd (F : ℤ × ℤ × ℤ) (t : ℤ) :
    (substitute F (T ^ t)).2.1 = F.2.1 + 2 * F.1 * t := by
  simp [substitute, ModularGroup.coe_T_zpow]; ring

-- Two matrices of `SL₂(ℤ)` with the same first column differ by some `T ^ t` on the right.
private theorem eq_mul_T {δ δ' : SL(2, ℤ)} (h0 : δ' 0 0 = δ 0 0) (h1 : δ' 1 0 = δ 1 0) :
    δ' = δ * T ^ (δ 1 1 * δ' 0 1 - δ 0 1 * δ' 1 1) := by
  have hd : δ 0 0 * δ 1 1 - δ 0 1 * δ 1 0 = 1 := by
    have := δ.det_coe; rwa [Matrix.det_fin_two] at this
  have hd' : δ' 0 0 * δ' 1 1 - δ' 0 1 * δ' 1 0 = 1 := by
    have := δ'.det_coe; rwa [Matrix.det_fin_two] at this
  rw [h0, h1] at hd'
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp only [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]
  fin_cases i <;> fin_cases j <;> simp [h0, h1]
  · linear_combination -(δ' 0 1) * hd + δ 0 1 * hd'
  · linear_combination -(δ' 1 1) * hd + δ 1 1 * hd'

-- The first column of `δ * T ^ t` is the first column of `δ`.
private theorem mul_T_col (δ : SL(2, ℤ)) (t : ℤ) :
    (δ * T ^ t) 0 0 = δ 0 0 ∧ (δ * T ^ t) 1 0 = δ 1 0 := by
  rw [Matrix.SpecialLinearGroup.coe_mul]
  simp [Matrix.mul_apply, Fin.sum_univ_two, ModularGroup.coe_T_zpow]

-- The `β ∈ [0, 2n)` with `β² ≡ D (mod 4n)`.
private def roots (D : ℤ) (n : ℕ) : Finset ℕ :=
  (Finset.range (2 * n)).filter fun b : ℕ => (4 * n : ℤ) ∣ (b : ℤ) ^ 2 - D

private theorem red_mem {D : ℤ} (hD : D < 0) {n : ℕ} (hn : 0 < n) {β : ℕ} (hβ : β ∈ roots D n) :
    red n D β ∈ reducedFormsOfDiscriminant D := by
  obtain ⟨hpe, hr⟩ := red_spec hn hD (Finset.mem_filter.1 hβ).2
  exact GaussClassNumberTotient.mem_reducedForms.2
    ⟨hr, by rw [hpe.discrim_eq, formOf_discrim (Finset.mem_filter.1 hβ).2]⟩

private theorem p₀_prop {D : ℤ} (hD : D < 0) {n : ℕ} (hn : 0 < n) {β : ℕ} (hβ : β ∈ roots D n)
    (s : Bool) :
    IsCoprime (if s then p₀ n D β else -p₀ n D β).1 (if s then p₀ n D β else -p₀ n D β).2 ∧
      val (red n D β) (if s then p₀ n D β else -p₀ n D β) = n := by
  have hdiv := (Finset.mem_filter.1 hβ).2
  have hval : val (red n D β) (p₀ n D β) = n := by
    have h := congrArg Prod.fst (formOf_eq hn hD hdiv); simp only [formOf] at h; rw [h]; rfl
  have hcop : IsCoprime (p₀ n D β).1 (p₀ n D β).2 := (gam n D β)⁻¹.isCoprime_col 0
  cases s
  · simp only [Bool.false_eq_true, ↓reduceIte, Prod.fst_neg, Prod.snd_neg]
    exact ⟨hcop.neg_neg, by rw [← hval]; simp only [val, Prod.fst_neg, Prod.snd_neg]; ring⟩
  · exact ⟨hcop, hval⟩

-- Every primitive representation of `n` by a reduced form comes from some `β` and a sign.
private theorem exists_beta {D : ℤ} (hfund : IsFundamentalDiscriminant D) (hD : D < -4) {n : ℕ}
    (hn : 0 < n) {q : ℤ × ℤ × ℤ} (hq : q ∈ reducedFormsOfDiscriminant D) {p : ℤ × ℤ}
    (hp : IsCoprime p.1 p.2) (hv : val q p = n) :
    ∃ β ∈ roots D n, q = red n D β ∧ (p = p₀ n D β ∨ p = -p₀ n D β) := by
  obtain ⟨hr, hdq⟩ := GaussClassNumberTotient.mem_reducedForms.1 hq
  obtain ⟨δ, h0, h1⟩ := hp.exists_SL2_col 0
  have h2n : (0 : ℤ) < 2 * n := by positivity
  set G := substitute q δ with hG
  have hG1 : G.1 = n := by
    rw [hG, show (substitute q δ).1 = val q (δ 0 0, δ 1 0) from rfl, h0, h1]; exact hv
  set k := G.2.1 / (2 * n)
  set β' := G.2.1 % (2 * n) with hβ'
  obtain ⟨hβ0, hβ1⟩ : 0 ≤ β' ∧ β' < 2 * n := ⟨Int.emod_nonneg _ h2n.ne', Int.emod_lt_of_pos _ h2n⟩
  set F := substitute G (T ^ (-k)) with hF
  have hF1 : F.1 = n := by rw [hF, substitute_T_fst, hG1]
  have hF2 : F.2.1 = β' := by rw [hF, substitute_T_snd, hG1, hβ', Int.emod_def]; ring
  have hFd : discrim F.1 F.2.1 F.2.2 = D := by
    rw [hF, discrim_substitute, hG, discrim_substitute, hdq]
  have hdiv : (4 * n : ℤ) ∣ β' ^ 2 - D :=
    ⟨F.2.2, by rw [← hFd]; simp only [discrim, hF1, hF2]; ring⟩
  have hF3 : F.2.2 = (β' ^ 2 - D) / (4 * n) := by
    rw [eq_comm, Int.ediv_eq_iff_eq_mul_right (by positivity) hdiv, ← hFd]
    simp only [discrim, hF1, hF2]; ring
  have hβnat : ((β'.toNat : ℕ) : ℤ) = β' := Int.toNat_of_nonneg hβ0
  have hdiv' : (4 * n : ℤ) ∣ ((β'.toNat : ℕ) : ℤ) ^ 2 - D := by rwa [hβnat]
  have hFeq : F = formOf n D (β'.toNat : ℕ) := by rw [hβnat]; exact Prod.ext hF1 (Prod.ext hF2 hF3)
  have hFq : F = substitute q (δ * T ^ (-k)) := by rw [hF, hG, substitute_mul]
  have hD0 : D < 0 := by omega
  have hqred : q = red n D (β'.toNat : ℕ) := eq_red hn hD0 hdiv' ⟨(δ * T ^ (-k))⁻¹, by
    rw [← hFeq, hFq, substitute_mul, mul_inv_cancel, substitute_one]⟩ hr
  refine ⟨β'.toNat, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hdiv'⟩, hqred, ?_⟩
  have hprim := gcd_eq_one_of_isFundamentalDiscriminant (hdq ▸ hfund)
  have haut : substitute (q.1, q.2.1, q.2.2) (δ * T ^ (-k) * gam n D (β'.toNat : ℕ)) =
      (q.1, q.2.1, q.2.2) := by
    change substitute q _ = q
    rw [← substitute_mul, ← hFq, hFeq, ← gam_spec hn hD0 hdiv', ← hqred]
  obtain ⟨hc0, hc1⟩ := mul_T_col δ (-k)
  rcases automorph hr hprim (hdq ▸ hD) haut with h | h
  · have he : δ * T ^ (-k) = (gam n D (β'.toNat : ℕ))⁻¹ := eq_inv_of_mul_eq_one_left h
    exact Or.inl (Prod.ext (by rw [← h0, ← hc0, he]; rfl) (by rw [← h1, ← hc1, he]; rfl))
  · have he : δ * T ^ (-k) = -(gam n D (β'.toNat : ℕ))⁻¹ := by
      rw [eq_mul_inv_of_mul_eq h, neg_one_mul]
    refine Or.inr (Prod.ext ?_ ?_)
    · rw [← h0, ← hc0, he]; simp [p₀, Matrix.SpecialLinearGroup.coe_neg]
    · rw [← h1, ← hc1, he]; simp [p₀, Matrix.SpecialLinearGroup.coe_neg]

-- The reduced form and the representation determine `β`.
private theorem beta_eq {D : ℤ} (hD : D < 0) {n : ℕ} (hn : 0 < n) {β₁ β₂ : ℕ}
    (h1 : β₁ ∈ roots D n) (h2 : β₂ ∈ roots D n) (hq : red n D β₁ = red n D β₂)
    (hp : p₀ n D β₁ = p₀ n D β₂ ∨ p₀ n D β₁ = -p₀ n D β₂) : β₁ = β₂ := by
  obtain ⟨hr1, hd1⟩ := Finset.mem_filter.1 h1
  obtain ⟨hr2, hd2⟩ := Finset.mem_filter.1 h2
  rw [Finset.mem_range] at hr1 hr2
  obtain ⟨δ₁, hδ₁, hc0, hc1⟩ : ∃ δ₁ : SL(2, ℤ), substitute (red n D β₂) δ₁ = formOf n D β₁ ∧
      δ₁ 0 0 = (gam n D β₂)⁻¹ 0 0 ∧ δ₁ 1 0 = (gam n D β₂)⁻¹ 1 0 := by
    rcases hp with hp | hp
    · exact ⟨(gam n D β₁)⁻¹, by rw [← hq, ← formOf_eq hn hD hd1], congrArg Prod.fst hp,
        congrArg Prod.snd hp⟩
    · have h0 := congrArg Prod.fst hp; have h1 := congrArg Prod.snd hp
      simp only [p₀, Prod.fst_neg, Prod.snd_neg] at h0 h1
      exact ⟨-(gam n D β₁)⁻¹, by rw [substitute_neg, ← hq, ← formOf_eq hn hD hd1],
        by simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, h0, neg_neg],
        by simp only [Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply, h1, neg_neg]⟩
  have hT := eq_mul_T (δ := δ₁) (δ' := (gam n D β₂)⁻¹) hc0.symm hc1.symm
  set t := δ₁ 1 1 * (gam n D β₂)⁻¹ 0 1 - δ₁ 0 1 * (gam n D β₂)⁻¹ 1 1
  have h := congrArg (fun F : ℤ × ℤ × ℤ => F.2.1)
    (show formOf n D β₂ = substitute (formOf n D β₁) (T ^ t) by
      rw [formOf_eq hn hD hd2, hT, ← substitute_mul, hδ₁])
  simp only [substitute_T_snd, formOf] at h
  have ht : t = 0 := by
    rcases lt_trichotomy t 0 with ht | ht | ht
    exacts [by nlinarith [show t ≤ -1 by omega], ht, by nlinarith [show 1 ≤ t by omega]]
  rw [ht] at h; omega

end PrimitiveRepresentationsRoots

open PrimitiveRepresentationsRoots

/-- **Primitive representations by the reduced forms and square roots of the discriminant.** Let
`D < -4` be a fundamental discriminant and `n ≥ 1`. Summed over the Gauss-reduced forms
`q = (a, b, c)` of discriminant `D` (`reducedFormsOfDiscriminant D`), the number of primitive
`(x, y) ∈ ℤ²` with `ax² + bxy + cy² = n` is twice the number of `β ∈ [0, 2n)` with
`β² ≡ D (mod 4n)`:
$$\sum_{q} \#\{(x, y) : \gcd(x, y) = 1,\ q(x, y) = n\} =
  2 \cdot \#\{\beta \in [0, 2n) : \beta^2 \equiv D \pmod{4n}\}.$$

Source: J. Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki
exposé 631, Astérisque 121–122 (1985), 309–323, §1.3 (p. 312), for the reduced forms and (1.3.2). -/
theorem sum_natCard_primitiveRepresentations {D : ℤ} (hD : IsFundamentalDiscriminant D)
    (h4 : D < -4) {n : ℕ} (hn : 0 < n) :
    ∑ q ∈ reducedFormsOfDiscriminant D,
        Nat.card {p : ℤ × ℤ // IsCoprime p.1 p.2 ∧
          q.1 * p.1 ^ 2 + q.2.1 * p.1 * p.2 + q.2.2 * p.2 ^ 2 = n} =
      2 * ((Finset.range (2 * n)).filter fun b : ℕ => (4 * n : ℤ) ∣ (b : ℤ) ^ 2 - D).card := by
  classical
  have hD0 : D < 0 := by omega
  set R := reducedFormsOfDiscriminant D
  let P : R → Type := fun q =>
    {p : ℤ × ℤ // IsCoprime p.1 p.2 ∧ q.1.1 * p.1 ^ 2 + q.1.2.1 * p.1 * p.2 + q.1.2.2 * p.2 ^ 2 = n}
  let G : roots D n × Bool → (Σ q : R, P q) := fun x =>
    ⟨⟨red n D x.1.1, red_mem hD0 hn x.1.2⟩,
      ⟨if x.2 then p₀ n D x.1.1 else -p₀ n D x.1.1, p₀_prop hD0 hn x.1.2 x.2⟩⟩
  have hp₀ : ∀ β : ℕ, p₀ n D β ≠ 0 := by
    intro β h
    have := (gam n D β)⁻¹.isCoprime_col 0
    rw [show (gam n D β)⁻¹ 0 0 = 0 from congrArg Prod.fst h,
      show (gam n D β)⁻¹ 1 0 = 0 from congrArg Prod.snd h] at this
    exact not_isCoprime_zero_zero this
  have zero_of_eq_neg : ∀ x : ℤ × ℤ, x = -x → x = 0 := fun x hx => by
    have h1 := congrArg Prod.fst hx; have h2 := congrArg Prod.snd hx
    simp only [Prod.fst_neg, Prod.snd_neg] at h1 h2
    exact Prod.ext (by simp; omega) (by simp; omega)
  have hinj : Function.Injective G := by
    rintro ⟨⟨β₁, hβ₁⟩, s₁⟩ ⟨⟨β₂, hβ₂⟩, s₂⟩ h
    simp only [G, Sigma.mk.inj_iff, Subtype.mk.injEq] at h
    obtain ⟨hq, hp⟩ := h
    have := (Subtype.heq_iff_coe_eq (by intro x; rw [hq])).1 hp
    have hpp : p₀ n D β₁ = p₀ n D β₂ ∨ p₀ n D β₁ = -p₀ n D β₂ := by
      cases s₁ <;> cases s₂ <;> simp only [Bool.false_eq_true, ↓reduceIte, neg_inj] at this
      exacts [Or.inl this, Or.inr (by rw [← this, neg_neg]), Or.inr this, Or.inl this]
    obtain rfl := beta_eq hD0 hn hβ₁ hβ₂ hq hpp
    cases s₁ <;> cases s₂ <;> simp only [Bool.false_eq_true, ↓reduceIte] at this
    · rfl
    · exact absurd (zero_of_eq_neg _ this.symm) (hp₀ β₁)
    · exact absurd (zero_of_eq_neg _ this) (hp₀ β₁)
    · rfl
  have hsurj : Function.Surjective G := by
    rintro ⟨⟨q, hq⟩, ⟨p, hp, hv⟩⟩
    obtain ⟨β, hβ, rfl, hpβ⟩ := exists_beta hD h4 hn hq hp hv
    rcases hpβ with rfl | rfl
    · exact ⟨(⟨β, hβ⟩, true), rfl⟩
    · exact ⟨(⟨β, hβ⟩, false), rfl⟩
  have : Finite (Σ q : R, P q) := Finite.of_surjective G hsurj
  have : ∀ q, Finite (P q) := fun q =>
    Finite.of_injective (fun p => (⟨q, p⟩ : Σ q : R, P q)) fun _ _ h => sigma_mk_injective h
  rw [← Finset.sum_coe_sort R, show ∑ q : R, _ = ∑ q : R, Nat.card (P q) from rfl, ← Nat.card_sigma,
    ← Nat.card_congr (Equiv.ofBijective G ⟨hinj, hsurj⟩), Nat.card_prod,
    Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_bool,
    mul_comm]
  rfl

end MetaMathlibExt
