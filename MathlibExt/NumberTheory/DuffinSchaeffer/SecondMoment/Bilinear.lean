/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment.Defs

/-!
# The bilinear upper bound

This file proves `bilinearStatement`, the bilinear upper bound of M. Hauke-Treuer, S. Vazquez and
A. Walker (*Proving the Duffin–Schaeffer conjecture without GCD graphs*, arXiv:2404.15123v2,
Lemma 3.1), in the specialisation of `MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment.Defs`.

Fix a prime $p$ and $i, j \ge 0$. Writing $v = p^i v_0$, $w = p^j w_0$ with $p \nmid v_0 w_0$
for the pairs of $\mathcal{E}$ with $\nu_p(v) = i$, $\nu_p(w) = j$, the pairs $(v_0, w_0)$ form
an admissible instance for the rescaled functions
$\psi'(v_0) = p^{j - \min(i,j)}\psi(p^i v_0)$, $\theta'(w_0) = p^{i - \min(i,j)}\theta(p^j w_0)$
and the constant $C - \mathbf{1}_{i \ne j}/t$, whose sets have fewer primes. The minimality
hypothesis applies to it, and undoing the rescaling of the weights gives the bound.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment

open Finset Real

/-- The $p$-adic splitting of a positive integer with $\nu_p(v) = k$. -/
private lemma slice_facts {p : ℕ} (hp : p.Prime) {k v : ℕ} (hv0 : v ≠ 0)
    (hk : v.factorization p = k) :
    p ^ k ∣ v ∧ ¬ p ∣ v / p ^ k ∧ v / p ^ k ≠ 0 ∧ p ^ k * (v / p ^ k) = v := by
  subst hk
  exact ⟨Nat.ordProj_dvd v p, Nat.not_dvd_ordCompl hp hv0, (Nat.ordCompl_pos p hv0).ne',
    Nat.mul_div_cancel' (Nat.ordProj_dvd v p)⟩

private lemma sq_gcd_dvd_mul (v w : ℕ) : Nat.gcd v w ^ 2 ∣ v * w := by
  rw [pow_two]
  exact Nat.mul_dvd_mul (Nat.gcd_dvd_left v w) (Nat.gcd_dvd_right v w)

/-- $\gcd(p^i v, p^j w) = p^{\min(i,j)} \gcd(v, w)$ for $p \nmid v w$. -/
private lemma gcd_pow_mul_pow_mul {p : ℕ} (hp : p.Prime) {v w : ℕ} (hv : ¬ p ∣ v)
    (hw : ¬ p ∣ w) (i j : ℕ) :
    Nat.gcd (p ^ i * v) (p ^ j * w) = p ^ min i j * Nat.gcd v w := by
  rcases le_total i j with h | h
  · have hj : p ^ j = p ^ i * p ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' h]
    rw [min_eq_left h, hj, mul_assoc, Nat.gcd_mul_left]
    congr 1
    exact Nat.Coprime.gcd_mul_left_cancel_right w
      (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hv))
  · have hi : p ^ i = p ^ j * p ^ (i - j) := by rw [← pow_add, Nat.add_sub_cancel' h]
    rw [min_eq_right h, hi, mul_assoc, Nat.gcd_mul_left]
    congr 1
    exact Nat.Coprime.gcd_mul_left_cancel v
      (Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hw))

/-- $p^i v \cdot p^j w / \gcd(p^i v, p^j w)^2 = p^{|i-j|} \cdot vw/\gcd(v,w)^2$ for $p \nmid vw$. -/
private lemma coreQuot_pow_mul_pow_mul {p : ℕ} (hp : p.Prime) {v w : ℕ} (hv : ¬ p ∣ v)
    (hw : ¬ p ∣ w) (i j : ℕ) :
    coreQuot (p ^ i * v) (p ^ j * w) = p ^ (i - j + (j - i)) * coreQuot v w := by
  unfold coreQuot
  rw [gcd_pow_mul_pow_mul hp hv hw, mul_pow]
  have hij : p ^ i * p ^ j = (p ^ min i j) ^ 2 * p ^ (i - j + (j - i)) := by
    rw [← pow_mul, ← pow_add, ← pow_add]
    congr 1
    omega
  have hpos : 0 < (p ^ min i j) ^ 2 := pow_pos (pow_pos hp.pos _) _
  calc p ^ i * v * (p ^ j * w) / ((p ^ min i j) ^ 2 * Nat.gcd v w ^ 2)
      = (p ^ min i j) ^ 2 * (p ^ (i - j + (j - i)) * (v * w)) /
          ((p ^ min i j) ^ 2 * Nat.gcd v w ^ 2) := by
        congr 1
        calc p ^ i * v * (p ^ j * w) = (p ^ i * p ^ j) * (v * w) := by ring
          _ = _ := by rw [hij]; ring
    _ = p ^ (i - j + (j - i)) * (v * w) / Nat.gcd v w ^ 2 := Nat.mul_div_mul_left _ _ hpos
    _ = p ^ (i - j + (j - i)) * (v * w / Nat.gcd v w ^ 2) :=
        Nat.mul_div_assoc _ (sq_gcd_dvd_mul v w)

/-- $L_t(p^i v, p^j w) \le L_t(v, w) + \mathbf{1}_{i \ne j}/t$ for $p \nmid vw$. -/
private lemma primeSumL_pow_mul_pow_mul_le {p : ℕ} (hp : p.Prime) {v w : ℕ} (hv0 : v ≠ 0)
    (hw0 : w ≠ 0) (hv : ¬ p ∣ v) (hw : ¬ p ∣ w) (i j : ℕ) {t : ℝ} (ht : 0 < t) :
    primeSumL t (p ^ i * v) (p ^ j * w) ≤ primeSumL t v w + if i = j then 0 else 1 / t := by
  unfold primeSumL
  rw [coreQuot_pow_mul_pow_mul hp hv hw]
  have hdvd := sq_gcd_dvd_mul v w
  have hc0 : coreQuot v w ≠ 0 := by
    intro h
    have h' := Nat.div_mul_cancel hdvd
    unfold coreQuot at h
    rw [h, zero_mul] at h'
    exact mul_ne_zero hv0 hw0 h'.symm
  have hpc : ¬ p ∣ coreQuot v w := fun h => by
    have : p ∣ v * w := h.trans (Nat.div_dvd_of_dvd hdvd)
    rcases (Nat.Prime.dvd_mul hp).1 this with h' | h'
    · exact hv h'
    · exact hw h'
  split_ifs with hij
  · subst hij
    simp
  · have hd : i - j + (j - i) ≠ 0 := by omega
    rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hc0, Nat.primeFactors_prime_pow hd hp,
      Finset.singleton_union, Finset.filter_insert]
    have hpn : p ∉ (coreQuot v w).primeFactors := fun h => hpc (Nat.dvd_of_mem_primeFactors h)
    split_ifs with htp
    · rw [Finset.sum_insert (fun h => hpn (Finset.mem_of_mem_filter _ h))]
      have : (1 : ℝ) / p ≤ 1 / t := one_div_le_one_div_of_le ht htp
      linarith
    · have : (0 : ℝ) ≤ 1 / t := by positivity
      linarith

/-- The weight of the rescaled function at $v_0$ with $p \nmid v_0$. -/
private lemma phiWeight_rescale (ψ : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) (s : ℝ) {v : ℕ}
    (hv0 : v ≠ 0) (hv : ¬ p ∣ v) :
    phiWeight (fun u ↦ if p ∣ u then 0 else s * ψ (p ^ k * u)) v =
      s * ((p : ℝ) ^ k / (Nat.totient (p ^ k) : ℝ)) * phiWeight ψ (p ^ k * v) := by
  have hcop : Nat.Coprime (p ^ k) v :=
    Nat.Coprime.pow_left _ ((Nat.Prime.coprime_iff_not_dvd hp).2 hv)
  have hφ : (Nat.totient (p ^ k) : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.2 (pow_pos hp.pos k)).ne'
  have hpk : (p : ℝ) ^ k ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  have hv' : (v : ℝ) ≠ 0 := by exact_mod_cast hv0
  simp only [phiWeight, hv, ↓reduceIte, Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_pow]
  field_simp

/-- The weight of a rescaled $p$-adic slice of `V`. -/
private lemma measV_rescale (ψ : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (k : ℕ) (s : ℝ)
    (V : Finset ℕ) (hV : 0 ∉ V) :
    measV (fun u ↦ if p ∣ u then 0 else s * ψ (p ^ k * u))
        ((V.filter fun v ↦ v.factorization p = k).image (· / p ^ k)) =
      s * ((p : ℝ) ^ k / (Nat.totient (p ^ k) : ℝ)) *
        measV ψ (V.filter fun v ↦ v.factorization p = k) := by
  unfold measV
  rw [Finset.sum_image, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro v hv
    rw [Finset.mem_filter] at hv
    obtain ⟨-, h2, h3, h4⟩ := slice_facts hp (fun h => hV (h ▸ hv.1)) hv.2
    rw [phiWeight_rescale ψ hp k s h3 h2, h4]
  · intro x hx y hy hxy
    have hx' := Finset.mem_filter.1 hx
    have hy' := Finset.mem_filter.1 hy
    obtain ⟨hx1, -⟩ := slice_facts hp (fun h => hV (h ▸ hx'.1)) hx'.2
    obtain ⟨hy1, -⟩ := slice_facts hp (fun h => hV (h ▸ hy'.1)) hy'.2
    exact (Nat.div_left_inj hx1 hy1).1 hxy

/-- The weight of a rescaled $p$-adic slice of `E`. -/
private lemma measE_rescale (ψ θ : ℕ → ℝ) {p : ℕ} (hp : p.Prime) (i j : ℕ) (s₁ s₂ : ℝ)
    (E : Finset (ℕ × ℕ)) (hE : ∀ e ∈ E, e.1 ≠ 0 ∧ e.2 ≠ 0) :
    measE (fun u ↦ if p ∣ u then 0 else s₁ * ψ (p ^ i * u))
        (fun u ↦ if p ∣ u then 0 else s₂ * θ (p ^ j * u))
        ((E.filter fun e ↦ e.1.factorization p = i ∧ e.2.factorization p = j).image
          fun e ↦ (e.1 / p ^ i, e.2 / p ^ j)) =
      s₁ * ((p : ℝ) ^ i / (Nat.totient (p ^ i) : ℝ)) *
          (s₂ * ((p : ℝ) ^ j / (Nat.totient (p ^ j) : ℝ))) *
        measE ψ θ (E.filter fun e ↦ e.1.factorization p = i ∧ e.2.factorization p = j) := by
  unfold measE
  rw [Finset.sum_image, Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro e he
    rw [Finset.mem_filter] at he
    obtain ⟨-, h2, h3, h4⟩ := slice_facts hp (hE e he.1).1 he.2.1
    obtain ⟨-, g2, g3, g4⟩ := slice_facts hp (hE e he.1).2 he.2.2
    change phiWeight _ (e.1 / p ^ i) * phiWeight _ (e.2 / p ^ j) = _
    rw [phiWeight_rescale ψ hp i s₁ h3 h2, phiWeight_rescale θ hp j s₂ g3 g2, h4, g4]
    ring
  · intro x hx y hy hxy
    have hx' := Finset.mem_filter.1 hx
    have hy' := Finset.mem_filter.1 hy
    obtain ⟨hx1, -⟩ := slice_facts hp (hE x hx'.1).1 hx'.2.1
    obtain ⟨hy1, -⟩ := slice_facts hp (hE y hy'.1).1 hy'.2.1
    obtain ⟨hx2, -⟩ := slice_facts hp (hE x hx'.1).2 hx'.2.2
    obtain ⟨hy2, -⟩ := slice_facts hp (hE y hy'.1).2 hy'.2.2
    simp only [Prod.mk.injEq] at hxy
    exact Prod.ext ((Nat.div_left_inj hx1 hy1).1 hxy.1) ((Nat.div_left_inj hx2 hy2).1 hxy.2)

/-- $D_{\psi',\theta'}(v_0, w_0) = D_{\psi,\theta}(p^i v_0, p^j w_0)$ for $p \nmid v_0 w_0$. -/
private lemma dGcd_rescale (ψ θ : ℕ → ℝ) {p : ℕ} (hp : p.Prime) {v w : ℕ} (hv : ¬ p ∣ v)
    (hw : ¬ p ∣ w) (i j : ℕ) :
    dGcd (fun u ↦ if p ∣ u then 0 else (p : ℝ) ^ (j - min i j) * ψ (p ^ i * u))
        (fun u ↦ if p ∣ u then 0 else (p : ℝ) ^ (i - min i j) * θ (p ^ j * u)) v w =
      dGcd ψ θ (p ^ i * v) (p ^ j * w) := by
  unfold dGcd
  simp only [hv, hw, ↓reduceIte]
  rw [gcd_pow_mul_pow_mul hp hv hw]
  have hi : (p : ℝ) ^ i = p ^ min i j * p ^ (i - min i j) := by
    rw [← pow_add]; congr 1; omega
  have hj : (p : ℝ) ^ j = p ^ min i j * p ^ (j - min i j) := by
    rw [← pow_add]; congr 1; omega
  have hm : (0 : ℝ) < p ^ min i j := pow_pos (by exact_mod_cast hp.pos) _
  have key : ∀ c g X Y : ℝ, 0 < c → max (c * X) (c * Y) / (c * g) = max X Y / g := by
    intro c g X Y hc
    rw [← mul_max_of_nonneg _ _ hc.le, mul_div_mul_left _ _ hc.ne']
  push_cast
  rw [hi, hj, ← key ((p : ℝ) ^ min i j) _ _ _ hm]
  congr 2 <;> ring

/-- The rescaled $p$-adic slices form an admissible instance with constant
$C - \mathbf{1}_{i \ne j}/t$. -/
private lemma admissible_sub {ψ θ : ℕ → ℝ} {V W : Finset ℕ} {t C : ℝ} {E : Finset (ℕ × ℕ)}
    (hA : Admissible ψ θ V W t C E) {p : ℕ} (hp : p.Prime) (i j : ℕ) :
    Admissible (fun u ↦ if p ∣ u then 0 else (p : ℝ) ^ (j - min i j) * ψ (p ^ i * u))
      (fun u ↦ if p ∣ u then 0 else (p : ℝ) ^ (i - min i j) * θ (p ^ j * u))
      ((V.filter fun v ↦ v.factorization p = i).image (· / p ^ i))
      ((W.filter fun w ↦ w.factorization p = j).image (· / p ^ j))
      t (C - if i = j then 0 else 1 / t)
      ((E.filter fun e ↦ e.1.factorization p = i ∧ e.2.factorization p = j).image
        fun e ↦ (e.1 / p ^ i, e.2 / p ^ j)) where
  ψ_nonneg n := by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (pow_nonneg (Nat.cast_nonneg p) _) (hA.ψ_nonneg _)
  θ_nonneg n := by
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (pow_nonneg (Nat.cast_nonneg p) _) (hA.θ_nonneg _)
  zero_notMem_V := by
    simp only [Finset.mem_image, Finset.mem_filter, not_exists, not_and]
    intro v hv hvi
    exact (slice_facts hp (fun h => hA.zero_notMem_V (h ▸ hv.1)) hv.2).2.2.1 hvi
  zero_notMem_W := by
    simp only [Finset.mem_image, Finset.mem_filter, not_exists, not_and]
    intro w hw hwj
    exact (slice_facts hp (fun h => hA.zero_notMem_W (h ▸ hw.1)) hw.2).2.2.1 hwj
  one_le_t := hA.one_le_t
  subset := by
    intro e he
    simp only [Finset.mem_image, Finset.mem_filter] at he
    obtain ⟨x, ⟨hxE, hx1, hx2⟩, rfl⟩ := he
    have hx := Finset.mem_product.1 (hA.subset hxE)
    exact Finset.mem_product.2 ⟨Finset.mem_image.2 ⟨x.1, Finset.mem_filter.2 ⟨hx.1, hx1⟩, rfl⟩,
      Finset.mem_image.2 ⟨x.2, Finset.mem_filter.2 ⟨hx.2, hx2⟩, rfl⟩⟩
  dGcd_le := by
    intro e he
    simp only [Finset.mem_image, Finset.mem_filter] at he
    obtain ⟨x, ⟨hxE, hx1, hx2⟩, rfl⟩ := he
    have hx := Finset.mem_product.1 (hA.subset hxE)
    obtain ⟨-, a2, -, a4⟩ := slice_facts hp (fun h => hA.zero_notMem_V (h ▸ hx.1)) hx1
    obtain ⟨-, b2, -, b4⟩ := slice_facts hp (fun h => hA.zero_notMem_W (h ▸ hx.2)) hx2
    change dGcd _ _ (x.1 / p ^ i) (x.2 / p ^ j) ≤ 1
    rw [dGcd_rescale ψ θ hp a2 b2 i j, a4, b4]
    exact hA.dGcd_le x hxE
  le_primeSumL := by
    intro e he
    simp only [Finset.mem_image, Finset.mem_filter] at he
    obtain ⟨x, ⟨hxE, hx1, hx2⟩, rfl⟩ := he
    have hx := Finset.mem_product.1 (hA.subset hxE)
    obtain ⟨-, a2, a3, a4⟩ := slice_facts hp (fun h => hA.zero_notMem_V (h ▸ hx.1)) hx1
    obtain ⟨-, b2, b3, b4⟩ := slice_facts hp (fun h => hA.zero_notMem_W (h ▸ hx.2)) hx2
    change _ ≤ primeSumL t (x.1 / p ^ i) (x.2 / p ^ j)
    have h1 := hA.le_primeSumL x hxE
    have h2 := primeSumL_pow_mul_pow_mul_le hp a3 b3 a2 b2 i j
      (lt_of_lt_of_le one_pos hA.one_le_t)
    rw [a4, b4] at h2
    linarith

/-- The primes of the rescaled slices are primes of `V`, `W` other than $p$. -/
private lemma primesOf_sub_subset {V W : Finset ℕ} {p : ℕ} (hp : p.Prime) (i j : ℕ) :
    primesOf ((V.filter fun v ↦ v.factorization p = i).image (· / p ^ i))
        ((W.filter fun w ↦ w.factorization p = j).image (· / p ^ j)) ⊆
      (primesOf V W).erase p := by
  intro q hq
  simp only [primesOf, Finset.mem_biUnion, Finset.mem_union, Finset.mem_image,
    Finset.mem_filter] at hq
  obtain ⟨a, ha, hqa⟩ := hq
  rw [Finset.mem_erase]
  simp only [primesOf, Finset.mem_biUnion, Finset.mem_union]
  rcases ha with ⟨v, ⟨hv, hvi⟩, rfl⟩ | ⟨w, ⟨hw, hwj⟩, rfl⟩
  · have hq' := Nat.mem_primeFactors.1 hqa
    have hv0 : v ≠ 0 := fun h => hq'.2.2 (by rw [h, Nat.zero_div])
    obtain ⟨h1, h2, -, -⟩ := slice_facts hp hv0 hvi
    exact ⟨fun h => h2 (h ▸ hq'.2.1), v, Or.inl hv,
      Nat.mem_primeFactors.2 ⟨hq'.1, hq'.2.1.trans (Nat.div_dvd_of_dvd h1), hv0⟩⟩
  · have hq' := Nat.mem_primeFactors.1 hqa
    have hw0 : w ≠ 0 := fun h => hq'.2.2 (by rw [h, Nat.zero_div])
    obtain ⟨h1, h2, -, -⟩ := slice_facts hp hw0 hwj
    exact ⟨fun h => h2 (h ▸ hq'.2.1), w, Or.inr hw,
      Nat.mem_primeFactors.2 ⟨hq'.1, hq'.2.1.trans (Nat.div_dvd_of_dvd h1), hw0⟩⟩

/-- The final real inequality: undoing the rescaling of the weights. -/
private lemma final_ineq {X MV MW K₁ K₂ s₁ s₂ r₁ r₂ B₁ B₂ pd : ℝ}
    (h : s₁ * r₁ * (s₂ * r₂) * X ≤
      B₁ * (s₁ * r₁ * MV * (s₂ * r₂ * MW) * (K₁ * K₂)) ^ (3 / 4 : ℝ))
    (hMV : 0 ≤ MV) (hMW : 0 ≤ MW) (hK₁ : 0 ≤ K₁) (hK₂ : 0 ≤ K₂) (hs : s₁ * s₂ = pd)
    (hpd : 0 < pd) (hs₁ : 0 < s₁) (hs₂ : 0 < s₂) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂)
    (hB₁ : 0 ≤ B₁) (hB : B₁ ≤ B₂) :
    X ≤ B₂ * pd ^ (-(1 / 4 : ℝ)) * (MV * MW * K₁ * K₂) ^ (3 / 4 : ℝ) := by
  have hc : 0 < s₁ * r₁ * (s₂ * r₂) :=
    mul_pos (mul_pos hs₁ (by linarith)) (mul_pos hs₂ (by linarith))
  have hpdc : pd ≤ s₁ * r₁ * (s₂ * r₂) := by
    have h1 : s₁ * s₂ * 1 ≤ s₁ * s₂ * (r₁ * r₂) :=
      mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hr₁ hr₂) (mul_pos hs₁ hs₂).le
    calc pd = s₁ * s₂ * 1 := by rw [hs, mul_one]
      _ ≤ s₁ * s₂ * (r₁ * r₂) := h1
      _ = s₁ * r₁ * (s₂ * r₂) := by ring
  have hQ : 0 ≤ MV * MW * K₁ * K₂ :=
    mul_nonneg (mul_nonneg (mul_nonneg hMV hMW) hK₁) hK₂
  rw [show s₁ * r₁ * MV * (s₂ * r₂ * MW) * (K₁ * K₂) =
      (s₁ * r₁ * (s₂ * r₂)) * (MV * MW * K₁ * K₂) by ring, Real.mul_rpow hc.le hQ,
    show (3 / 4 : ℝ) = 1 + -(1 / 4) by norm_num, Real.rpow_add hc, Real.rpow_one] at h
  have h2 : X ≤ B₁ * (s₁ * r₁ * (s₂ * r₂)) ^ (-(1 / 4 : ℝ)) *
      (MV * MW * K₁ * K₂) ^ (1 + -(1 / 4) : ℝ) := by
    refine le_of_mul_le_mul_left ?_ hc
    calc s₁ * r₁ * (s₂ * r₂) * X ≤ _ := h
      _ = _ := by ring
  have h3 : (s₁ * r₁ * (s₂ * r₂)) ^ (-(1 / 4 : ℝ)) ≤ pd ^ (-(1 / 4 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hpd hpdc (by norm_num)
  rw [show (1 + -(1 / 4) : ℝ) = 3 / 4 by norm_num] at h2
  exact h2.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul hB h3 (Real.rpow_nonneg hc.le _) (hB₁.trans hB)) (Real.rpow_nonneg hQ _))

/-- **The bilinear upper bound** (Hauke-Treuer–Vazquez–Walker, Lemma 3.1, arXiv:2404.15123v2). For
$B \ge 1$, an admissible instance satisfying the minimality hypothesis `SmallerHold`, a prime
$p \in \mathcal{P}$ and $i, j \ge 0$, writing $V_i$, $W_j$ for the elements of `V`, `W` with
$p$-adic valuation $i$, $j$,
$\mu(\mathcal{E} \cap (V_i \times W_j)) \le B^{P - \mathbf{1}_{p \le p_0}} p^{-|i-j|/4}
(\mu(V_i)\mu(W_j)e^{-Ct}e^{\mathbf{1}_{i \ne j}})^{3/4}$. -/
theorem bilinearStatement : BilinearStatement := by
  intro B p0 ψ θ V W t C E hB hA hS p hpP i j
  have hp : p.Prime := by
    obtain ⟨a, -, ha⟩ := Finset.mem_biUnion.1 hpP
    exact Nat.prime_of_mem_primeFactors ha
  have ht : 0 < t := lt_of_lt_of_le one_pos hA.one_le_t
  have hsub := primesOf_sub_subset (V := V) (W := W) hp i j
  have hcard : (primesOf ((V.filter fun v ↦ v.factorization p = i).image (· / p ^ i))
      ((W.filter fun w ↦ w.factorization p = j).image (· / p ^ j))).card <
      (primesOf V W).card :=
    lt_of_le_of_lt (Finset.card_le_card hsub) (Finset.card_erase_lt_of_mem hpP)
  have hbig : boundExponent p0 ((V.filter fun v ↦ v.factorization p = i).image (· / p ^ i))
      ((W.filter fun w ↦ w.factorization p = j).image (· / p ^ j)) ≤
      boundExponent p0 V W - if p ≤ p0 then 1 else 0 := by
    unfold boundExponent
    have hsub' : (primesOf ((V.filter fun v ↦ v.factorization p = i).image (· / p ^ i))
        ((W.filter fun w ↦ w.factorization p = j).image (· / p ^ j))).filter (· ≤ p0) ⊆
        ((primesOf V W).filter (· ≤ p0)).erase p := by
      intro q hq
      rw [Finset.mem_filter] at hq
      have := hsub hq.1
      rw [Finset.mem_erase] at this ⊢
      exact ⟨this.1, Finset.mem_filter.2 ⟨this.2, hq.2⟩⟩
    have h1 := Finset.card_le_card hsub'
    split_ifs with hp0
    · have hmem : p ∈ (primesOf V W).filter (· ≤ p0) := Finset.mem_filter.2 ⟨hpP, hp0⟩
      rw [Finset.card_erase_of_mem hmem] at h1
      have := Finset.card_pos.2 ⟨p, hmem⟩
      omega
    · have := h1.trans (Finset.card_erase_le)
      omega
  have hE0 : ∀ e ∈ E, e.1 ≠ 0 ∧ e.2 ≠ 0 := fun e he ↦
    ⟨fun h ↦ hA.zero_notMem_V (h ▸ (Finset.mem_product.1 (hA.subset he)).1),
      fun h ↦ hA.zero_notMem_W (h ▸ (Finset.mem_product.1 (hA.subset he)).2)⟩
  have hexp : exp (-((C - if i = j then 0 else 1 / t) * t)) =
      exp (-(C * t)) * (if i = j then 1 else exp 1) := by
    split_ifs
    · simp
    · rw [← exp_add]
      congr 1
      field_simp
      ring
  have hb := hS _ _ _ _ _ _ (admissible_sub hA hp i j) hcard
  unfold BoundHolds at hb
  rw [measE_rescale ψ θ hp i j _ _ E hE0, measV_rescale ψ hp i _ V hA.zero_notMem_V,
    measV_rescale θ hp j _ W hA.zero_notMem_W, hexp] at hb
  have hφ : ∀ k, 1 ≤ (p : ℝ) ^ k / (Nat.totient (p ^ k) : ℝ) := fun k ↦ by
    have hpos : (0 : ℝ) < Nat.totient (p ^ k) := by
      exact_mod_cast Nat.totient_pos.2 (pow_pos hp.pos k)
    rw [one_le_div hpos]
    exact_mod_cast Nat.totient_le (p ^ k)
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hs : (p : ℝ) ^ (j - min i j) * (p : ℝ) ^ (i - min i j) = (p : ℝ) ^ (i - j + (j - i)) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow : ((p : ℝ) ^ (i - j + (j - i))) ^ (-(1 / 4 : ℝ)) =
      (p : ℝ) ^ (-((i - j + (j - i) : ℕ) : ℝ) / 4) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
    congr 1
    ring
  have hfin := final_ineq hb (measV_nonneg hA.ψ_nonneg _) (measV_nonneg hA.θ_nonneg _)
    (exp_pos _).le (by split_ifs <;> positivity) hs (pow_pos hp0 _) (pow_pos hp0 _)
    (pow_pos hp0 _) (hφ i) (hφ j) (pow_nonneg (by linarith) _) (pow_le_pow_right₀ hB hbig)
  rwa [hpow] at hfin

end MathlibExt.NumberTheory.DuffinSchaeffer.SecondMoment
