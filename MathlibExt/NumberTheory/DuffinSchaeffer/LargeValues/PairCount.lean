/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DuffinSchaeffer.CRTCount
public import MathlibExt.NumberTheory.DuffinSchaeffer.LargeValues.Sieve
public import Mathlib.RingTheory.Int.Basic

/-!
# A pair count for the large-values case of the Duffin–Schaeffer conjecture

For positive integers $q, r$ and reals $k_q, k_r \ge 1/2$, the number of pairs $(a, b)$ with
$0 \le a < q$, $0 \le b < r$, $\gcd(a, q) = \gcd(b, r) = 1$ and $|ar - bq| \le k_q r + k_r q$ is
$\ll [q = r]\varphi(q) + (k_q r + k_r q)\frac{\varphi(q)}{q}\frac{\varphi(r)}{r}$. This is the
counting step of the Pollington–Vaughan overlap estimate (A. D. Pollington and R. C. Vaughan,
*The $k$-dimensional Duffin and Schaeffer conjecture*, Mathematika 37 (1990), 190–200; see also
D. Koukoulopoulos and J. Maynard, *On the Duffin–Schaeffer conjecture*, Ann. of Math. 192
(2020), Lemmas 5.2 and 5.3) in the range $k_q, k_r \ge 1/2$, where the product over the large
primes is bounded and Legendre's sieve suffices.

The pairs are sorted by $m = a r_1 - b q_1$ ($d = \gcd(q, r)$, $q = d q_1$, $r = d r_1$); each
fibre is counted by the Chinese remainder theorem
(`card_filter_range_forall_primeFactors`) and the
sum over $m$ by Legendre's bound, using $q_1 r_1 \le X^2$ for $X = k_q r_1 + k_r q_1$.

## Main results

* `card_pairs_le`: the pair count.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.DuffinSchaeffer.LargeValues

open Finset

/-- The local factor at a prime `p ∣ d` in the count of `card_fiber_le`. -/
private noncomputable def localFactor (n : ℕ) (m : ℤ) (p : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ)) * if ¬ p ∣ n ∧ ¬ (p : ℤ) ∣ m then 1 - 1 / (p : ℝ) else 1

/-- **The fibre count.** For `d = gcd(q, r)`, `q = d q₁`, `r = d r₁`, the pairs `0 ≤ a < q`,
`0 ≤ b < r` with `gcd(a, q) = gcd(b, r) = 1` and `a r₁ - b q₁ = m` number at most
`d ∏_{p ∣ d} localFactor (q₁ r₁) m p` (Chinese remainder theorem over `t = ⌊a / q₁⌋ < d`). -/
private lemma card_fiber_le (q r : ℕ) (hq : 0 < q) (m : ℤ) :
    (#{ab ∈ range q ×ˢ range r | ab.1.Coprime q ∧ ab.2.Coprime r ∧
        (ab.1 : ℤ) * (r / q.gcd r : ℕ) - ab.2 * (q / q.gcd r : ℕ) = m} : ℝ) ≤
      q.gcd r * ∏ p ∈ (q.gcd r).primeFactors,
        localFactor ((q / q.gcd r) * (r / q.gcd r)) m p := by
  set d := q.gcd r with hd
  set q1 := q / d with hq1
  set r1 := r / d with hr1
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ hq
  have hqd : q = d * q1 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q r)).symm
  have hrd : r = d * r1 := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q r)).symm
  have hq10 : 0 < q1 := Nat.div_pos (Nat.gcd_le_left _ hq) hd0
  have hcop : q1.Coprime r1 := Nat.coprime_div_gcd_div_gcd hd0
  set S := {ab ∈ range q ×ˢ range r | ab.1.Coprime q ∧ ab.2.Coprime r ∧
        (ab.1 : ℤ) * r1 - ab.2 * q1 = m} with hS
  have hRHS : 0 ≤ (d : ℝ) * ∏ p ∈ d.primeFactors, localFactor (q1 * r1) m p := by
    refine mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun p hp ↦ ?_)
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    have : 0 ≤ 1 - 1 / (p : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]; exact hp1
    unfold localFactor; split_ifs <;> positivity
  rcases S.eq_empty_or_nonempty with hSe | ⟨⟨a', b'⟩, hab'⟩
  · rw [hSe, card_empty, Nat.cast_zero]; exact hRHS
  simp only [hS, mem_filter, mem_product, mem_range] at hab'
  obtain ⟨⟨ha'q, hb'r⟩, -, -, hm'⟩ := hab'
  set A : ℤ := a' - q1 * (a' / q1 : ℕ) with hA
  set B : ℤ := b' - r1 * (a' / q1 : ℕ) with hB
  -- every element of the fiber has the form `(A + q1 t, B + r1 t)` with `t = a / q1`
  have hform : ∀ ab ∈ S, (ab.1 : ℤ) = A + q1 * (ab.1 / q1 : ℕ) ∧
      (ab.2 : ℤ) = B + r1 * (ab.1 / q1 : ℕ) := by
    intro ab hab
    simp only [hS, mem_filter, mem_product, mem_range] at hab
    obtain ⟨-, -, -, hm⟩ := hab
    have hdiv : (q1 : ℤ) ∣ (ab.1 : ℤ) - a' := by
      have : (q1 : ℤ) ∣ ((ab.1 : ℤ) - a') * r1 := ⟨ab.2 - b', by linarith⟩
      exact (Int.isCoprime_iff_gcd_eq_one.2 (by simpa using hcop)).dvd_of_dvd_mul_right this
    have hmod : ab.1 % q1 = a' % q1 := (Nat.modEq_iff_dvd.2 hdiv).symm
    have h1 : (ab.1 : ℤ) = q1 * (ab.1 / q1 : ℕ) + (ab.1 % q1 : ℕ) := by
      exact_mod_cast (Nat.div_add_mod ab.1 q1).symm
    have h2 : (a' : ℤ) = q1 * (a' / q1 : ℕ) + (a' % q1 : ℕ) := by
      exact_mod_cast (Nat.div_add_mod a' q1).symm
    have hAeq : A = (ab.1 % q1 : ℕ) := by rw [hA, hmod]; linarith
    refine ⟨by rw [hAeq]; linarith, ?_⟩
    have hq1ne : (q1 : ℤ) ≠ 0 := by exact_mod_cast hq10.ne'
    apply mul_right_cancel₀ hq1ne
    rw [hB]
    have : ((ab.1 : ℤ) - a') * r1 = ((ab.2 : ℤ) - b') * q1 := by linarith
    nlinarith [this]
  set P : ℕ → ℕ → Prop := fun p t ↦ ¬ (p : ℤ) ∣ (A + q1 * (t : ℤ)) * (B + r1 * (t : ℤ)) with hPdef
  have hP : ∀ p t, P p t ↔ P p (t % p) := by
    intro p t
    have ht : (t : ℤ) ≡ ((t % p : ℕ) : ℤ) [ZMOD p] := by
      exact_mod_cast (Nat.mod_modEq t p).symm
    have hf : (A + q1 * (t : ℤ)) * (B + r1 * (t : ℤ)) ≡
        (A + q1 * ((t % p : ℕ) : ℤ)) * (B + r1 * ((t % p : ℕ) : ℤ)) [ZMOD p] := by
      gcongr
    simp only [hPdef, Int.dvd_iff_emod_eq_zero, hf.eq]
  set T := {t ∈ range d | ∀ p ∈ d.primeFactors, P p t} with hT
  have hST : #S ≤ #T := by
    refine card_le_card_of_injOn (fun ab ↦ ab.1 / q1) ?_ ?_
    · intro ab hab
      have hf := hform ab hab
      simp only [hS, coe_filter, Set.mem_ofPred_eq, mem_product, mem_range] at hab
      obtain ⟨⟨ha, hb⟩, haq, hbr, -⟩ := hab
      simp only [hT, coe_filter, Set.mem_ofPred_eq, mem_range]
      refine ⟨Nat.div_lt_of_lt_mul (by rw [mul_comm, ← hqd]; exact ha), fun p hp ↦ ?_⟩
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      simp only [hPdef, ← hf.1, ← hf.2]
      intro h
      rcases (Int.Prime.dvd_mul' hpp h) with h | h
      · have : p ∣ ab.1 := by exact_mod_cast h
        exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes haq this
          (hpd.trans (Nat.gcd_dvd_left q r)))
      · have : p ∣ ab.2 := by exact_mod_cast h
        exact hpp.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hbr this
          (hpd.trans (Nat.gcd_dvd_right q r)))
    · intro ab hab ab' hab' h
      have hf := hform ab hab
      have hf' := hform ab' hab'
      simp only at h
      rw [h] at hf
      have e1 : ab.1 = ab'.1 := by exact_mod_cast hf.1.trans hf'.1.symm
      have e2 : ab.2 = ab'.2 := by exact_mod_cast hf.2.trans hf'.2.symm
      exact Prod.ext e1 e2
  have hdens : #{t ∈ range d | ∀ p ∈ d.primeFactors, P p t} * ∏ p ∈ d.primeFactors, p =
      d * ∏ p ∈ d.primeFactors, #{u ∈ range p | P p u} := by
    rw [card_filter_range_forall_primeFactors d P fun p _ ↦ hP p, mul_right_comm,
      Nat.div_mul_cancel (Nat.prod_primeFactors_dvd d)]
  have hprodpos : (0 : ℝ) < ∏ p ∈ d.primeFactors, (p : ℝ) :=
    prod_pos fun p hp ↦ by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos
  have hTeq : (#T : ℝ) = d * ∏ p ∈ d.primeFactors, (#{u ∈ range p | P p u} : ℝ) / p := by
    rw [prod_div_distrib, ← mul_div_assoc, eq_div_iff hprodpos.ne', hT]
    have h := congrArg (Nat.cast : ℕ → ℝ) hdens
    push_cast at h
    exact h
  have hmAB : A * r1 - B * q1 = m := by rw [hA, hB, ← hm']; ring
  calc (#S : ℝ) ≤ #T := by exact_mod_cast hST
    _ = _ := hTeq
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_left (prod_le_prod₀
        (fun p _ ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) fun p hp ↦ ?_)
        (Nat.cast_nonneg _)
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
      have hp0 : (0 : ℝ) < p := by linarith
      have e : #{u ∈ range p | P p u} = #((range p).filter fun u : ℕ ↦
          ¬ (p : ℤ) ∣ (A + q1 * (u : ℤ)) * (B + r1 * (u : ℤ))) := by
        rfl
      unfold localFactor
      split_ifs with hc
      · have hQ : ¬ p ∣ q1 := fun h ↦ hc.1 (h.mul_right _)
        have hR : ¬ p ∣ r1 := fun h ↦ hc.1 (h.mul_left _)
        have := card_nonroot_le_sub_two hpp A B hQ hR (hmAB ▸ hc.2)
        have h' : (#{u ∈ range p | P p u} : ℝ) ≤ p - 2 := by
          have : #{u ∈ range p | P p u} + 2 ≤ p := by rw [e]; have := hpp.two_le; omega
          have : ((#{u ∈ range p | P p u} + 2 : ℕ) : ℝ) ≤ p := by exact_mod_cast this
          push_cast at this; linarith
        rw [div_le_iff₀ hp0]
        have : (1 - 1 / (p : ℝ)) * (1 - 1 / p) * p = p - 2 + 1 / p := by field_simp; ring
        rw [this]; have : 0 < 1 / (p : ℝ) := by positivity
        linarith
      · have hQR : ¬ (p ∣ q1 ∧ p ∣ r1) := fun h ↦ hpp.one_lt.ne'
          (Nat.eq_one_of_dvd_coprimes hcop h.1 h.2)
        have := card_nonroot_le_sub_one hpp A B hQR
        have h' : (#{u ∈ range p | P p u} : ℝ) ≤ p - 1 := by
          have : #{u ∈ range p | P p u} + 1 ≤ p := by rw [e]; have := hpp.two_le; omega
          have : ((#{u ∈ range p | P p u} + 1 : ℕ) : ℝ) ≤ p := by exact_mod_cast this
          push_cast at this; linarith
        rw [div_le_iff₀ hp0, mul_one]
        have : (1 - 1 / (p : ℝ)) * p = p - 1 := by field_simp
        rw [this]; exact h'

/-- The product of the local factors splits off `∏_{p ∈ s} (1 - 1/p)`. -/
private lemma prod_localFactor (s : Finset ℕ) (n : ℕ) (m : ℤ) :
    ∏ p ∈ s, localFactor n m p = (∏ p ∈ s, (1 - 1 / (p : ℝ))) *
      ∏ p ∈ s.filter (fun p ↦ ¬ p ∣ n), (if ¬ (p : ℤ) ∣ m then 1 - 1 / (p : ℝ) else 1) := by
  unfold localFactor
  rw [prod_mul_distrib, prod_filter]
  congr 1
  refine prod_congr rfl fun p _ ↦ ?_
  by_cases h1 : p ∣ n <;> by_cases h2 : (p : ℤ) ∣ m <;> simp [h1, h2]

/-- Legendre's bound in the form used for the sum over `m`. -/
private lemma card_coprime_Icc_div_le (N n : ℕ) (hn : n ≠ 0) (T : Finset ℕ)
    (hT : ∀ p ∈ T, p.Prime) :
    (#{m' ∈ Icc 1 (N / ∏ p ∈ T, p) | m'.Coprime n} : ℝ) ≤
      N * (∏ p ∈ T, ((p : ℝ) ^ (1 : ℝ))⁻¹) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) +
        2 ^ n.primeFactors.card * Real.sqrt N * ∏ p ∈ T, ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
  set e := ∏ p ∈ T, p with he
  have he0 : 0 < e := prod_pos fun p hp ↦ (hT p hp).pos
  have he0' : (0 : ℝ) < e := by exact_mod_cast he0
  have hPn : 0 ≤ ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := prod_nonneg fun p hp ↦ by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  have h1 : (∏ p ∈ T, ((p : ℝ) ^ (1 : ℝ))⁻¹) = 1 / e := by
    rw [he]; push_cast; simp [Real.rpow_one, prod_inv_distrib]
  have h2 : (∏ p ∈ T, ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹) = 1 / Real.sqrt e := by
    simp_rw [← Real.sqrt_eq_rpow]
    rw [prod_inv_distrib, ← Real.sqrt_prod _ (fun p _ ↦ Nat.cast_nonneg p), he]
    push_cast; simp
  rw [h1, h2]
  have hnn : 0 ≤ (2 : ℝ) ^ n.primeFactors.card * Real.sqrt N * (1 / Real.sqrt e) := by positivity
  by_cases hle : e ≤ N
  · have hM : ((N / e : ℕ) : ℝ) ≤ N * (1 / e) := by
      rw [mul_one_div]; exact Nat.cast_div_le
    have hs : 1 ≤ Real.sqrt N * (1 / Real.sqrt e) := by
      rw [mul_one_div, one_le_div (Real.sqrt_pos.2 he0')]
      exact Real.sqrt_le_sqrt (by exact_mod_cast hle)
    calc _ ≤ ((N / e : ℕ) : ℝ) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) +
          2 ^ n.primeFactors.card := card_coprime_Icc_le _ n hn
      _ ≤ _ := by
          rw [mul_assoc (2 ^ _ : ℝ)]
          gcongr
          exact le_mul_of_one_le_right (by positivity) hs
  · have : N / e = 0 := Nat.div_eq_of_lt (by omega)
    rw [this]
    simp only [Icc_eq_empty_of_lt zero_lt_one, filter_empty, card_empty, Nat.cast_zero]
    have : 0 ≤ (N : ℝ) * (1 / e) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) := by positivity
    linarith

/-- **The sum over `m`.** -/
private lemma sum_prod_ite_le (N n : ℕ) (hn : n ≠ 0) (D : Finset ℕ) (hD : ∀ p ∈ D, p.Prime) :
    ∑ m ∈ (Icc (-(N : ℤ)) N).filter (fun m ↦ Int.gcd m n = 1),
        ∏ p ∈ D, (if ¬ (p : ℤ) ∣ m then 1 - 1 / (p : ℝ) else 1) ≤
      (if n = 1 then 1 else 0) + 2 * (∏ p ∈ D, (1 - 1 / (p : ℝ))) *
        (weightConst 1 * N * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) +
          weightConst (1 / 2) * 2 ^ n.primeFactors.card * Real.sqrt N) := by
  classical
  set Mset := (Icc (-(N : ℤ)) N).filter (fun m ↦ Int.gcd m n = 1)
  set Pn := ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ))
  set PD := ∏ p ∈ D, (1 - 1 / (p : ℝ))
  have hD2 : ∀ p ∈ D, 2 ≤ p := fun p hp ↦ (hD p hp).two_le
  have hD1 : ∀ p ∈ D, 1 ≤ p := fun p hp ↦ (hD p hp).one_le
  simp_rw [prod_ite_dvd_eq_sum]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have hcnt : ∀ T ∈ D.powerset, (∑ m ∈ Mset, if ∀ p ∈ T, (p : ℤ) ∣ m then (1 : ℝ) else 0) ≤
      (if n = 1 then 1 else 0) + 2 * (N * (∏ p ∈ T, ((p : ℝ) ^ (1 : ℝ))⁻¹) * Pn +
        2 ^ n.primeFactors.card * Real.sqrt N * ∏ p ∈ T, ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
    intro T hT
    have hTp : ∀ p ∈ T, p.Prime := fun p hp ↦ hD p (mem_powerset.1 hT hp)
    rw [← natCast_card_filter, filter_filter]
    have h := card_Icc_int_le N n T hTp
    have h' : (#{m ∈ Icc (-(N : ℤ)) N | Int.gcd m n = 1 ∧ ∀ p ∈ T, (p : ℤ) ∣ m} : ℝ) ≤
        (if n = 1 then 1 else 0) + 2 * #{m' ∈ Icc 1 (N / ∏ p ∈ T, p) | m'.Coprime n} := by
      have := (Nat.cast_le (α := ℝ)).2 h
      push_cast at this
      convert this using 2
    refine h'.trans ?_
    gcongr
    exact card_coprime_Icc_div_le N n hn T hTp
  calc ∑ T ∈ D.powerset, primeWeight D T * ∑ m ∈ Mset, (if ∀ p ∈ T, (p : ℤ) ∣ m then 1 else 0)
      ≤ ∑ T ∈ D.powerset, primeWeight D T * ((if n = 1 then 1 else 0) +
          2 * (N * (∏ p ∈ T, ((p : ℝ) ^ (1 : ℝ))⁻¹) * Pn +
            2 ^ n.primeFactors.card * Real.sqrt N * ∏ p ∈ T, ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹)) :=
        sum_le_sum fun T hT ↦ mul_le_mul_of_nonneg_left (hcnt T hT) (primeWeight_nonneg hD1)
    _ = (if n = 1 then 1 else 0) * (∑ T ∈ D.powerset, primeWeight D T) +
          2 * N * Pn * (∑ T ∈ D.powerset, primeWeight D T * ∏ p ∈ T, ((p : ℝ) ^ (1 : ℝ))⁻¹) +
          2 * 2 ^ n.primeFactors.card * Real.sqrt N *
            (∑ T ∈ D.powerset, primeWeight D T * ∏ p ∈ T, ((p : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
        rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        refine sum_congr rfl fun T _ ↦ ?_
        ring
    _ ≤ (if n = 1 then 1 else 0) * 1 + 2 * N * Pn * (weightConst 1 * PD) +
          2 * 2 ^ n.primeFactors.card * Real.sqrt N * (weightConst (1 / 2) * PD) := by
        rw [sum_primeWeight]
        have hPn : 0 ≤ Pn := prod_nonneg fun p hp ↦ by
          have : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
          rw [sub_nonneg, div_le_one (by linarith)]; exact this
        gcongr
        · exact sum_weight_mul_rpow_le D hD2 one_pos
        · exact sum_weight_mul_rpow_le D hD2 (by norm_num)
    _ = _ := by ring

/-- `∏_{p ∣ q} (1 - 1/p) ∏_{p ∣ r} (1 - 1/p)` regrouped along `d = gcd(q, r)` and
`n = (q/d)(r/d)`. -/
private lemma prod_primeFactors_mul_prod (q r : ℕ) (hq : 0 < q) (hr : 0 < r) :
    (∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ))) * ∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ)) =
      (∏ p ∈ (q.gcd r).primeFactors, (1 - 1 / (p : ℝ))) *
        ((∏ p ∈ (q.gcd r).primeFactors.filter
            (fun p ↦ ¬ p ∣ (q / q.gcd r) * (r / q.gcd r)), (1 - 1 / (p : ℝ))) *
          ∏ p ∈ ((q / q.gcd r) * (r / q.gcd r)).primeFactors, (1 - 1 / (p : ℝ))) := by
  classical
  set d := q.gcd r
  set n := (q / d) * (r / d)
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ hq
  have hqd : q = d * (q / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q r)).symm
  have hrd : r = d * (r / d) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q r)).symm
  have hq1 : 0 < q / d := Nat.div_pos (Nat.gcd_le_left _ hq) hd0
  have hr1 : 0 < r / d := Nat.div_pos (Nat.gcd_le_right _ hr) hd0
  have hn0 : n ≠ 0 := by positivity
  set f : ℕ → ℝ := fun p ↦ 1 - 1 / (p : ℝ)
  rw [← prod_union_inter]
  have hinter : q.primeFactors ∩ r.primeFactors = d.primeFactors :=
    (Nat.primeFactors_gcd hq.ne' hr.ne').symm
  have hunion : q.primeFactors ∪ r.primeFactors =
      d.primeFactors.filter (fun p ↦ ¬ p ∣ n) ∪ n.primeFactors := by
    ext p
    simp only [mem_union, mem_filter, Nat.mem_primeFactors]
    constructor
    · rintro (⟨hp, hpq, -⟩ | ⟨hp, hpr, -⟩)
      · by_cases hpn : p ∣ n
        · exact Or.inr ⟨hp, hpn, hn0⟩
        · rw [hqd] at hpq
          rcases (Nat.Prime.dvd_mul hp).1 hpq with h | h
          · exact Or.inl ⟨⟨hp, h, hd0.ne'⟩, hpn⟩
          · exact absurd (h.mul_right _) hpn
      · by_cases hpn : p ∣ n
        · exact Or.inr ⟨hp, hpn, hn0⟩
        · rw [hrd] at hpr
          rcases (Nat.Prime.dvd_mul hp).1 hpr with h | h
          · exact Or.inl ⟨⟨hp, h, hd0.ne'⟩, hpn⟩
          · exact absurd (h.mul_left _) hpn
    · rintro (⟨⟨hp, hpd, -⟩, -⟩ | ⟨hp, hpn, -⟩)
      · exact Or.inl ⟨hp, hpd.trans (Nat.gcd_dvd_left q r), hq.ne'⟩
      · rcases (Nat.Prime.dvd_mul hp).1 hpn with h | h
        · exact Or.inl ⟨hp, h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q r)), hq.ne'⟩
        · exact Or.inr ⟨hp, h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right q r)), hr.ne'⟩
  have hdisj : Disjoint (d.primeFactors.filter (fun p ↦ ¬ p ∣ n)) n.primeFactors := by
    rw [disjoint_left]
    intro p hp hp'
    exact (mem_filter.1 hp).2 (Nat.dvd_of_mem_primeFactors hp')
  rw [hinter, hunion, prod_union hdisj]
  ring

/-- **Pair count** (the large-values case of the Pollington–Vaughan overlap estimate). There is
an absolute constant `C` such that for positive integers `q, r` and reals `k_q, k_r ≥ 1/2`, the
number of pairs `(a, b)` with `0 ≤ a < q`, `0 ≤ b < r`, `gcd(a, q) = gcd(b, r) = 1` and
`|a r - b q| ≤ k_q r + k_r q` is at most
`[q = r] φ(q) + C (k_q r + k_r q) (φ(q)/q) (φ(r)/r)`. -/
theorem card_pairs_le : ∃ C : ℝ, 0 < C ∧ ∀ q r : ℕ, 0 < q → 0 < r → ∀ kq kr : ℝ,
    1 / 2 ≤ kq → 1 / 2 ≤ kr →
      (#{ab ∈ range q ×ˢ range r | ab.1.Coprime q ∧ ab.2.Coprime r ∧
          |(ab.1 : ℝ) * r - ab.2 * q| ≤ kq * r + kr * q} : ℝ) ≤
        (if q = r then (Nat.totient q : ℝ) else 0) +
          C * (kq * r + kr * q) * (Nat.totient q / q) * (Nat.totient r / r) := by
  classical
  refine ⟨2 * (weightConst 1 + 256 ^ 6 * weightConst (1 / 2)), by
    unfold weightConst; positivity, ?_⟩
  intro q r hq hr kq kr hkq hkr
  set d := q.gcd r with hd
  set q1 := q / d with hq1
  set r1 := r / d with hr1
  set n := q1 * r1 with hn
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ hq
  have hqd : q = d * q1 := (Nat.mul_div_cancel' (Nat.gcd_dvd_left q r)).symm
  have hrd : r = d * r1 := (Nat.mul_div_cancel' (Nat.gcd_dvd_right q r)).symm
  have hq10 : 0 < q1 := Nat.div_pos (Nat.gcd_le_left _ hq) hd0
  have hr10 : 0 < r1 := Nat.div_pos (Nat.gcd_le_right _ hr) hd0
  have hcop : q1.Coprime r1 := Nat.coprime_div_gcd_div_gcd hd0
  have hn0 : n ≠ 0 := by positivity
  set Y := kq * r + kr * q with hY
  set X := kq * r1 + kr * q1 with hX
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hYX : Y = d * X := by
    rw [hY, hX, hqd, hrd]; push_cast; ring
  have hX0 : 0 ≤ X := by rw [hX]; positivity
  have hnX : (n : ℝ) ≤ X ^ 2 := by
    rw [hn, hX]; push_cast
    have h1 : (q1 : ℝ) / 2 ≤ kr * q1 := by
      have : (0 : ℝ) ≤ q1 := Nat.cast_nonneg _
      nlinarith
    have h2 : (r1 : ℝ) / 2 ≤ kq * r1 := by
      have : (0 : ℝ) ≤ r1 := Nat.cast_nonneg _
      nlinarith
    nlinarith [sq_nonneg ((q1 : ℝ) - r1)]
  set N := ⌊X⌋₊ with hN
  have hNX : (N : ℝ) ≤ X := Nat.floor_le hX0
  set Mset := (Icc (-(N : ℤ)) N).filter (fun m ↦ Int.gcd m n = 1) with hMset
  set S : ℤ → Finset (ℕ × ℕ) := fun m ↦ {ab ∈ range q ×ˢ range r | ab.1.Coprime q ∧
      ab.2.Coprime r ∧ (ab.1 : ℤ) * (r / q.gcd r : ℕ) - ab.2 * (q / q.gcd r : ℕ) = m} with hS
  -- every pair lies in the fiber of its `m = a r₁ - b q₁`
  have hsub : {ab ∈ range q ×ˢ range r | ab.1.Coprime q ∧ ab.2.Coprime r ∧
      |(ab.1 : ℝ) * r - ab.2 * q| ≤ kq * r + kr * q} ⊆ Mset.biUnion S := by
    intro ab hab
    simp only [mem_filter, mem_product, mem_range] at hab
    obtain ⟨⟨ha, hb⟩, haq, hbr, hY'⟩ := hab
    set m : ℤ := (ab.1 : ℤ) * r1 - ab.2 * q1 with hm
    have hmR : |(ab.1 : ℝ) * r - ab.2 * q| = d * |(m : ℝ)| := by
      rw [hm, hqd, hrd]; push_cast
      rw [show (ab.1 : ℝ) * (d * r1) - ab.2 * (d * q1) = d * (ab.1 * r1 - ab.2 * q1) by ring,
        abs_mul, abs_of_pos hd0']
    have hmX : |(m : ℝ)| ≤ X := by
      have : (d : ℝ) * |(m : ℝ)| ≤ d * X := by rw [← hmR, ← hYX]; exact hY'
      exact le_of_mul_le_mul_left this hd0'
    have hmN : m.natAbs ≤ N := by
      apply Nat.le_floor
      rw [Nat.cast_natAbs, Int.cast_abs]; exact hmX
    have hgcd : Int.gcd m n = 1 := by
      change Nat.gcd m.natAbs (n : ℤ).natAbs = 1
      rw [Int.natAbs_natCast]
      have hnq : ∀ k, k.Prime → k ∣ q1 → k ∣ r1 → False := fun k hk h1 h2 ↦
        hk.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hcop h1 h2)
      refine Nat.Coprime.mul_right (Nat.coprime_of_dvd fun k hk hkm hkq ↦ ?_)
        (Nat.coprime_of_dvd fun k hk hkm hkr ↦ ?_)
      · have h1 : (k : ℤ) ∣ m := Int.natCast_dvd.2 hkm
        have h2 : (k : ℤ) ∣ (ab.1 : ℤ) * r1 := by
          have : (ab.1 : ℤ) * r1 = m + ab.2 * q1 := by rw [hm]; ring
          rw [this]; exact dvd_add h1 ((Int.natCast_dvd_natCast.2 hkq).mul_left _)
        have h3 : k ∣ ab.1 * r1 := by exact_mod_cast h2
        rcases (Nat.Prime.dvd_mul hk).1 h3 with h | h
        · exact hk.one_lt.ne' (Nat.eq_one_of_dvd_coprimes haq h
            (hkq.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left q r))))
        · exact hnq k hk hkq h
      · have h1 : (k : ℤ) ∣ m := Int.natCast_dvd.2 hkm
        have h2 : (k : ℤ) ∣ (ab.2 : ℤ) * q1 := by
          have : (ab.2 : ℤ) * q1 = ab.1 * r1 - m := by rw [hm]; ring
          rw [this]; exact dvd_sub ((Int.natCast_dvd_natCast.2 hkr).mul_left _) h1
        have h3 : k ∣ ab.2 * q1 := by exact_mod_cast h2
        rcases (Nat.Prime.dvd_mul hk).1 h3 with h | h
        · exact hk.one_lt.ne' (Nat.eq_one_of_dvd_coprimes hbr h
            (hkr.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right q r))))
        · exact hnq k hk h hkr
    refine mem_biUnion.2 ⟨m, ?_, ?_⟩
    · simp only [hMset, mem_filter, mem_Icc]
      exact ⟨⟨by omega, by omega⟩, hgcd⟩
    · simp only [hS, mem_filter, mem_product, mem_range]
      exact ⟨⟨ha, hb⟩, haq, hbr, rfl⟩
  set Pd := ∏ p ∈ d.primeFactors, (1 - 1 / (p : ℝ)) with hPd
  set DD := d.primeFactors.filter (fun p ↦ ¬ p ∣ n) with hDD
  set PD := ∏ p ∈ DD, (1 - 1 / (p : ℝ)) with hPD
  set Pn := ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) with hPn
  have hnonneg : ∀ s : Finset ℕ, (∀ p ∈ s, p.Prime) → 0 ≤ ∏ p ∈ s, (1 - 1 / (p : ℝ)) :=
    fun s hs ↦ prod_nonneg fun p hp ↦ by
      have : (1 : ℝ) ≤ p := by exact_mod_cast (hs p hp).one_le
      rw [sub_nonneg, div_le_one (by linarith)]; exact this
  have hPd0 : 0 ≤ Pd := hnonneg _ fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  have hPD0 : 0 ≤ PD := hnonneg _ fun p hp ↦ Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
  have hPn0 : 0 ≤ Pn := hnonneg _ fun p hp ↦ Nat.prime_of_mem_primeFactors hp
  set K1 := weightConst 1
  set K2 := weightConst (1 / 2)
  have hK1 : 0 ≤ K1 := by unfold K1 weightConst; positivity
  have hK2 : 0 ≤ K2 := by unfold K2 weightConst; positivity
  have hmsum := sum_prod_ite_le N n hn0 DD fun p hp ↦
    Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1
  have htwo := two_pow_card_primeFactors_le hn0 hX0 hnX
  have hsqrt : Real.sqrt N * Real.sqrt X ≤ X := by
    calc Real.sqrt N * Real.sqrt X ≤ Real.sqrt X * Real.sqrt X := by
          gcongr
      _ = X := Real.mul_self_sqrt hX0
  have hbig : K1 * N * Pn + K2 * 2 ^ n.primeFactors.card * Real.sqrt N ≤
      (K1 + 256 ^ 6 * K2) * X * Pn := by
    have h1 : K1 * N * Pn ≤ K1 * X * Pn := by gcongr
    have h2 : K2 * 2 ^ n.primeFactors.card * Real.sqrt N ≤ K2 * 256 ^ 6 * X * Pn := by
      calc K2 * 2 ^ n.primeFactors.card * Real.sqrt N
          ≤ K2 * (256 ^ 6 * Real.sqrt X * Pn) * Real.sqrt N := by gcongr
        _ = K2 * 256 ^ 6 * (Real.sqrt N * Real.sqrt X) * Pn := by ring
        _ ≤ K2 * 256 ^ 6 * X * Pn := by gcongr
    nlinarith
  have hfirst : (d : ℝ) * Pd * (if n = 1 then 1 else 0) ≤
      if q = r then (Nat.totient q : ℝ) else 0 := by
    split_ifs with h1 h2
    · rw [mul_one]
      have hq1' : q1 = 1 := Nat.eq_one_of_mul_eq_one_right h1
      have : q = d := by rw [hqd, hq1', mul_one]
      rw [this, cast_totient_eq_mul_prod]
    · exfalso
      apply h2
      rw [hqd, hrd, Nat.eq_one_of_mul_eq_one_right h1, Nat.eq_one_of_mul_eq_one_left h1]
    · rw [mul_zero]; exact Nat.cast_nonneg _
    · rw [mul_zero]
  have hprod := prod_primeFactors_mul_prod q r hq hr
  have hφq : (Nat.totient q : ℝ) / q = ∏ p ∈ q.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [cast_totient_eq_mul_prod, mul_div_cancel_left₀ _ (by exact_mod_cast hq.ne')]
  have hφr : (Nat.totient r : ℝ) / r = ∏ p ∈ r.primeFactors, (1 - 1 / (p : ℝ)) := by
    rw [cast_totient_eq_mul_prod, mul_div_cancel_left₀ _ (by exact_mod_cast hr.ne')]
  calc _ ≤ (#(Mset.biUnion S) : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ ∑ m ∈ Mset, (#(S m) : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ m ∈ Mset, (d : ℝ) * ∏ p ∈ d.primeFactors, localFactor n m p :=
        sum_le_sum fun m _ ↦ card_fiber_le q r hq m
    _ = (d : ℝ) * Pd * ∑ m ∈ Mset, ∏ p ∈ DD, (if ¬ (p : ℤ) ∣ m then 1 - 1 / (p : ℝ) else 1) := by
        rw [mul_sum]
        refine sum_congr rfl fun m _ ↦ ?_
        rw [prod_localFactor, mul_assoc]
    _ ≤ (d : ℝ) * Pd * ((if n = 1 then 1 else 0) + 2 * PD * (K1 * N * Pn +
          K2 * 2 ^ n.primeFactors.card * Real.sqrt N)) := by
        gcongr
    _ ≤ (d : ℝ) * Pd * (if n = 1 then 1 else 0) +
          (d : ℝ) * Pd * (2 * PD * ((K1 + 256 ^ 6 * K2) * X * Pn)) := by
        rw [mul_add]; gcongr
    _ ≤ _ := by
        have key : 2 * (K1 + 256 ^ 6 * K2) * Y * ((Nat.totient q : ℝ) / q) *
            ((Nat.totient r : ℝ) / r) =
              (d : ℝ) * Pd * (2 * PD * ((K1 + 256 ^ 6 * K2) * X * Pn)) := by
          rw [hφq, hφr, mul_assoc _ (∏ p ∈ q.primeFactors, _), hprod, hYX]
          ring
        rw [key]
        linarith [hfirst]

end MathlibExt.NumberTheory.DuffinSchaeffer.LargeValues
