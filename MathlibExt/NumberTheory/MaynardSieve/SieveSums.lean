/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Defs
public import MathlibExt.NumberTheory.MaynardSieve.ShiftDiscrepancy
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Data.Nat.Squarefree
import MathlibExt.NumberTheory.MaynardSieve.Diagonal.Arith
import Mathlib.Tactic

/-!
# Maynard's sieve sums: expansion and counting in residue classes

The sieve weight `w(n) = 1[n ≡ v₀ (mod W)] (∑_{d_i ∣ n + h_i} λ_d)^2` of Maynard's Section 5,
the expansion of `S₁ = ∑ w(n)` and of `∑ w(n) Λ(n + h_m)` into the quadratic forms of
Maynard's Lemmas 5.1 and 5.2 with explicit error terms, and the elementary counting facts they
use (Chinese remainder theorem, counts in residue classes, prime powers).

Source: J. Maynard, *Small gaps between primes*, Ann. of Math. 181 (2015), 383-413
(numbering of arXiv:1311.4600v3), Section 5, proofs of Lemmas 5.1 and 5.2.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.MaynardSieve

open Finset


/-- **Divisibility of a shift as a congruence.** For `L ≠ 0`, `L ∣ n + c` if and only if `n ≡ (L -
1) c (mod L)`. -/
private theorem dvd_add_iff_modEq {L n c : ℕ} (hL : L ≠ 0) : L ∣ n + c ↔ n ≡ (L - 1) * c
    [MOD L] := by
  have hLc : (L - 1) * c + c = L * c := by
    rcases Nat.exists_eq_succ_of_ne_zero hL with ⟨t, rfl⟩
    simp [Nat.succ_mul]
  constructor
  · intro h
    apply Nat.ModEq.add_right_cancel' c
    rw [hLc]
    exact ((Nat.modEq_zero_iff_dvd.mpr h).trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_mul_right L c)).symm)
  · intro h
    have := Nat.ModEq.add_right c h
    rw [hLc] at this
    exact Nat.modEq_zero_iff_dvd.mp (this.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right L c)))

/-- **Factors of a squarefree product are coprime.** If `∏ᵢ dᵢ` is squarefree, then `dᵢ` and `dⱼ`
are coprime for `i ≠ j`. -/
theorem coprime_apply_of_squarefree_prod {ι : Type*} [Fintype ι] {d : ι → ℕ}
    (hd : Squarefree (∏ i, d i)) {i j : ι} (hij : i ≠ j) : Nat.Coprime (d i) (d j) := by
  classical
  have hdvd : d i * d j ∣ ∏ l, d l := by
    rw [← Finset.prod_pair hij]
    exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
  exact Nat.coprime_of_squarefree_mul (hd.squarefree_of_dvd hdvd)

/-- **Chinese remainder theorem for a finite family.** For pairwise coprime nonzero moduli `sᵢ` and
residues `aᵢ` there is `b` such that `n ≡ aᵢ (mod sᵢ)` for all `i` if and only if `n ≡ b (mod ∏
sᵢ)`. -/
private theorem exists_forall_modEq_iff {ι : Type*} [Fintype ι] (s a : ι → ℕ)
    (hs : ∀ i, s i ≠ 0) (hp : Pairwise (Function.onFun Nat.Coprime s)) :
    ∃ b, ∀ n, (∀ i, n ≡ a i [MOD s i]) ↔ n ≡ b [MOD ∏ i, s i] := by
  classical
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset a s Finset.univ (fun i _ => hs i)
    (fun i _ j _ hij => hp hij)
  refine ⟨b, fun n => ⟨fun hn => ?_, fun hn i => ?_⟩⟩
  · have hdvd : ∀ i ∈ (Finset.univ : Finset ι), ((s i : ℕ) : ℤ) ∣ (b : ℤ) - n := fun i _ =>
      ((hn i).trans (hb i (Finset.mem_univ _)).symm).dvd
    have hcop : (↑(Finset.univ : Finset ι) : Set ι).Pairwise
        (Function.onFun IsCoprime fun i => ((s i : ℕ) : ℤ)) := fun i _ j _ hij =>
      Nat.isCoprime_iff_coprime.mpr (hp hij)
    have := Finset.prod_dvd_of_coprime hcop hdvd
    rw [← Nat.cast_prod] at this
    exact (Nat.modEq_iff_dvd.mpr this)
  · exact (hn.of_dvd (Finset.dvd_prod_of_mem s (Finset.mem_univ i))).trans
      (hb i (Finset.mem_univ _))

/-- **Residue classes in a dyadic interval.** For `q > 0`, the number of `n ∈ [N, 2N)` with `n ≡ v
(mod q)` differs from `N / q` by at most `1`. -/
private theorem abs_card_Ico_filter_modEq_sub_le (N q v : ℕ) (hq : 0 < q) :
    |(#{n ∈ Ico N (2 * N) | n ≡ v [MOD q]} : ℝ) - N / q| ≤ 1 := by
  have h := Nat.Ico_filter_modEq_card N (2 * N) hq v
  set X : ℚ := ((2 * N : ℕ) - v : ℚ) / q with hX
  set Y : ℚ := ((N : ℕ) - v : ℚ) / q with hY
  have hXY : X - Y = N / q := by
    rw [hX, hY]; field_simp; push_cast; ring
  have h1 := Int.ceil_lt_add_one X
  have h2 := Int.le_ceil X
  have h3 := Int.ceil_lt_add_one Y
  have h4 := Int.le_ceil Y
  have hmono : ⌈Y⌉ ≤ ⌈X⌉ := Int.ceil_mono (by
    have : (0 : ℚ) ≤ N / q := by positivity
    linarith)
  have hmax : max (⌈X⌉ - ⌈Y⌉) 0 = ⌈X⌉ - ⌈Y⌉ := max_eq_left (by omega)
  have hc : ((#{n ∈ Ico N (2 * N) | n ≡ v [MOD q]} : ℕ) : ℚ) = ((⌈X⌉ - ⌈Y⌉ : ℤ) : ℚ) := by
    rw [← hmax]; exact_mod_cast h
  have hq' : ((N : ℚ) / q) - 1 ≤ ((#{n ∈ Ico N (2 * N) | n ≡ v [MOD q]} : ℕ) : ℚ) ∧
      ((#{n ∈ Ico N (2 * N) | n ≡ v [MOD q]} : ℕ) : ℚ) ≤ (N : ℚ) / q + 1 := by
    rw [hc]; push_cast; constructor <;> linarith
  rw [abs_le]
  constructor
  · have := hq'.1
    have : ((N : ℚ) / q - 1 : ℚ) ≤ _ := this
    have h' := (Rat.cast_le (K := ℝ)).mpr this
    push_cast at h'
    linarith
  · have h' := (Rat.cast_le (K := ℝ)).mpr hq'.2
    push_cast at h'
    linarith

/-- **The sieve congruences form one residue class.** If `W` and the `Lᵢ` are nonzero and pairwise
coprime, the conditions `n ≡ v₀ (mod W)` and `Lᵢ ∣ n + cᵢ` for all `i` define one residue class
modulo `W ∏ Lᵢ` (Maynard, *Small gaps between primes*, arXiv:1311.4600v3, Section 5). -/
private theorem exists_sieveClass {k : ℕ} (W v₀ : ℕ) (L c : Fin k → ℕ) (hW : W ≠ 0)
    (hL : ∀ i, L i ≠ 0)
    (hWL : ∀ i, Nat.Coprime W (L i)) (hLL : Pairwise (Function.onFun Nat.Coprime L)) :
    ∃ b, ∀ n, (n ≡ v₀ [MOD W] ∧ ∀ i, L i ∣ n + c i) ↔ n ≡ b [MOD W * ∏ i, L i] := by
  let s : Option (Fin k) → ℕ := fun o => o.elim W L
  let a : Option (Fin k) → ℕ := fun o => o.elim v₀ fun i => (L i - 1) * c i
  have hs : ∀ o, s o ≠ 0 := by
    rintro (_ | i)
    · exact hW
    · exact hL i
  have hp : Pairwise (Function.onFun Nat.Coprime s) := by
    rintro (_ | i) (_ | j) hij
    · exact absurd rfl hij
    · exact hWL j
    · exact (hWL i).symm
    · exact hLL (fun h => hij (by rw [h]))
  obtain ⟨b, hb⟩ := exists_forall_modEq_iff s a hs hp
  refine ⟨b, fun n => ?_⟩
  rw [← show (∏ o, s o) = W * ∏ i, L i from Fintype.prod_option s, ← hb n]
  constructor
  · rintro ⟨h0, h1⟩ (_ | i)
    · exact h0
    · exact (dvd_add_iff_modEq (hL i)).mp (h1 i)
  · intro h
    exact ⟨h none, fun i => (dvd_add_iff_modEq (hL i)).mpr (h (some i))⟩

/-- **Counting the sieve congruences.** If `W` and the `Lᵢ` are nonzero and pairwise coprime, the
number of `n ∈ [N, 2N)` with `n ≡ v₀ (mod W)` and `Lᵢ ∣ n + cᵢ` for all `i` differs from `N / (W ∏
Lᵢ)` by at most `1` (Maynard, *Small gaps between primes*, arXiv:1311.4600v3, Section 5). -/
private theorem abs_card_sieveClass_sub_le {k : ℕ} (N W v₀ : ℕ) (L c : Fin k → ℕ) (hW : W ≠ 0)
    (hL : ∀ i, L i ≠ 0) (hWL : ∀ i, Nat.Coprime W (L i))
    (hLL : Pairwise (Function.onFun Nat.Coprime L)) :
    |(#{n ∈ Ico N (2 * N) | n ≡ v₀ [MOD W] ∧ ∀ i, L i ∣ n + c i} : ℝ) -
      N / (W * ∏ i, L i : ℕ)| ≤ 1 := by
  obtain ⟨b, hb⟩ := exists_sieveClass W v₀ L c hW hL hWL hLL
  have hq : 0 < W * ∏ i, L i :=
    Nat.pos_of_ne_zero (mul_ne_zero hW (Finset.prod_ne_zero_iff.mpr fun i _ => hL i))
  have := abs_card_Ico_filter_modEq_sub_le N (W * ∏ i, L i) b hq
  simp_rw [hb]
  exact this

private theorem le_log_of_prime_pow_le {p j X : ℕ} (hp : p.Prime) (h : p ^ j ≤ X) :
    j ≤ Nat.log 2 X := by
  exact Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left hp.two_le j).trans h)

/-- **Prime powers sharing a factor with `q`.** For `q ≠ 0` and a finite set `s ⊆ [0, X]`, the sum
of `Λ(m)` over `m ∈ s` not coprime to `q` is at most `ω(q) ⌊log₂ X⌋ log X`. -/
private theorem sum_vonMangoldt_not_coprime_le (s : Finset ℕ) (q X : ℕ) (hq0 : q ≠ 0)
    (hs : ∀ m ∈ s, m ≤ X) :
    ∑ m ∈ s with ¬ Nat.Coprime m q, ArithmeticFunction.vonMangoldt m ≤
      (q.primeFactors.card * Nat.log 2 X : ℕ) * Real.log X := by
  classical
  set T := (s.filter fun m => ¬ Nat.Coprime m q).filter fun m => IsPrimePow m
  have hsplit : ∑ m ∈ s with ¬ Nat.Coprime m q, ArithmeticFunction.vonMangoldt m =
      ∑ m ∈ T, ArithmeticFunction.vonMangoldt m := by
    refine (Finset.sum_filter_of_ne fun m _ hm => ?_).symm
    by_contra h
    exact hm (ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr h)
  have hsub : T ⊆ (q.primeFactors ×ˢ Finset.Icc 1 (Nat.log 2 X)).image
      (fun x : ℕ × ℕ => x.1 ^ x.2) := by
    intro m hm
    simp only [T, Finset.mem_filter] at hm
    obtain ⟨⟨hms, hcop⟩, hpp⟩ := hm
    obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    refine Finset.mem_image.mpr ⟨(p, j), ?_, rfl⟩
    have hpq : p ∣ q := by
      by_contra hpq
      exact hcop (Nat.Coprime.pow_left j ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpq))
    simp only [Finset.mem_product, Nat.mem_primeFactors, Finset.mem_Icc]
    exact ⟨⟨hp, hpq, hq0⟩, hj, le_log_of_prime_pow_le hp (hs _ hms)⟩
  rw [hsplit]
  calc ∑ m ∈ T, ArithmeticFunction.vonMangoldt m ≤ ∑ m ∈ T, Real.log X := by
        refine Finset.sum_le_sum fun m hm => ?_
        refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
        have hmT := hm
        simp only [T, Finset.mem_filter] at hm
        have hm0 : 0 < m := hm.2.pos
        exact Real.log_le_log (by exact_mod_cast hm0) (by exact_mod_cast hs m hm.1.1)
    _ = T.card * Real.log X := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (q.primeFactors.card * Nat.log 2 X : ℕ) * Real.log X := by
        have hX : 0 ≤ Real.log X := Real.log_natCast_nonneg X
        refine mul_le_mul_of_nonneg_right ?_ hX
        have := (Finset.card_le_card hsub).trans Finset.card_image_le
        rw [Finset.card_product, Nat.card_Icc] at this
        exact_mod_cast (by simpa using this)

/-- **Proper prime powers are rare.** A finite set `s ⊆ [0, X]` contains at most `⌊√X⌋ ⌊log₂ X⌋`
prime powers that are not primes. -/
theorem card_filter_properPrimePow_le (s : Finset ℕ) (X : ℕ) (hs : ∀ m ∈ s, m ≤ X) :
    #{m ∈ s | IsPrimePow m ∧ ¬ m.Prime} ≤ Nat.sqrt X * Nat.log 2 X := by
  classical
  have hsub : {m ∈ s | IsPrimePow m ∧ ¬ m.Prime} ⊆
      (Finset.Icc 1 (Nat.sqrt X) ×ˢ Finset.Icc 2 (Nat.log 2 X)).image
        (fun x : ℕ × ℕ => x.1 ^ x.2) := by
    intro m hm
    simp only [Finset.mem_filter] at hm
    obtain ⟨hms, hpp, hnp⟩ := hm
    obtain ⟨p, j, hp, hj, rfl⟩ := (isPrimePow_nat_iff _).mp hpp
    have hj2 : 2 ≤ j := by
      by_contra h
      have : j = 1 := by omega
      subst this
      exact hnp (by simpa using hp)
    have hX := hs _ hms
    refine Finset.mem_image.mpr ⟨(p, j), ?_, rfl⟩
    simp only [Finset.mem_product, Finset.mem_Icc]
    refine ⟨⟨hp.one_lt.le, Nat.le_sqrt.mpr ?_⟩, hj2, ?_⟩
    · calc p * p = p ^ 2 := by ring
        _ ≤ p ^ j := Nat.pow_le_pow_right hp.pos hj2
        _ ≤ X := hX
    · exact Nat.le_log_of_pow_le (by norm_num) ((Nat.pow_le_pow_left hp.two_le j).trans hX)
  calc #{m ∈ s | IsPrimePow m ∧ ¬ m.Prime} ≤ _ := Finset.card_le_card hsub
    _ ≤ _ := Finset.card_image_le
    _ ≤ Nat.sqrt X * Nat.log 2 X := by
      rw [Finset.card_product, Nat.card_Icc, Nat.card_Icc]
      exact Nat.mul_le_mul (by omega) (by omega)

/-- **A large prime cannot divide two shifts.** If `a ≠ b` are both smaller than `p`, then `p`
cannot divide both `x + a` and `x + b`. -/
private theorem false_of_prime_dvd_shifts {p a b x : ℕ} (hab : a ≠ b) (ha : a < p) (hb : b < p)
    (h1 : p ∣ x + a) (h2 : p ∣ x + b) : False := by
  rcases lt_or_gt_of_ne hab with h | h
  · have hd : p ∣ (x + b) - (x + a) := Nat.dvd_sub h2 h1
    rw [show x + b - (x + a) = b - a by omega] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
  · have hd : p ∣ (x + a) - (x + b) := Nat.dvd_sub h1 h2
    rw [show x + a - (x + b) = a - b by omega] at hd
    have := Nat.le_of_dvd (by omega) hd
    omega
variable {k : ℕ}
/-- **The sieve sum.** `∑_{d ∈ [1, M]^k, dᵢ ∣ n + hᵢ} λ_d`, the inner sum of Maynard's weight
(Maynard, *Small gaps between primes*, arXiv:1311.4600v3, Section 5). -/
noncomputable def sieveSum (M : ℕ) (h : Fin k → ℕ) (lam : (Fin k → ℕ) → ℝ) (n : ℕ) : ℝ :=
  ∑ d ∈ sieveBox k M with ∀ i, d i ∣ n + h i, lam d

/-- **Maynard's sieve weight.** `w(n) = (∑_{dᵢ ∣ n + hᵢ} λ_d)²` if `n ≡ v₀ (mod W)` and `0`
otherwise (Maynard, *Small gaps between primes*, arXiv:1311.4600v3, Section 5), display (5.1). -/
noncomputable def sieveWeight (M W v₀ : ℕ) (h : Fin k → ℕ) (lam : (Fin k → ℕ) → ℝ) (n : ℕ) : ℝ :=
  if n ≡ v₀ [MOD W] then sieveSum M h lam n ^ 2 else 0

/-- **Expansion of a weighted sieve sum.** `∑_{n ∈ s} w(n) f(n) = ∑_{d, e} λ_d λ_e ∑_{n ∈ s, n ≡ v₀
(W), [dᵢ, eᵢ] ∣ n + hᵢ} f(n)` (Maynard, *Small gaps between primes*, arXiv:1311.4600v3, Section 5).
-/
private theorem sum_sieveWeight_mul (M W v₀ : ℕ) (h : Fin k → ℕ) (lam : (Fin k → ℕ) → ℝ)
    (s : Finset ℕ) (f : ℕ → ℝ) :
    ∑ n ∈ s, sieveWeight M W v₀ h lam n * f n =
      ∑ d ∈ sieveBox k M, ∑ e ∈ sieveBox k M, lam d * lam e *
        ∑ n ∈ s with n ≡ v₀ [MOD W] ∧ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i, f n := by
  have key : ∀ n, sieveWeight M W v₀ h lam n * f n =
      ∑ d ∈ sieveBox k M, ∑ e ∈ sieveBox k M,
        if n ≡ v₀ [MOD W] ∧ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i then lam d * lam e * f n else 0 := by
    intro n
    unfold sieveWeight sieveSum
    split_ifs with hW
    · rw [sq, Finset.sum_mul_sum, Finset.sum_mul, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_filter]
      split_ifs with hd
      · rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : ∀ i, e i ∣ n + h i
        · have : ∀ i, Nat.lcm (d i) (e i) ∣ n + h i := fun i => Nat.lcm_dvd (hd i) (he i)
          simp [he, this, hW]
        · have : ¬ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i := fun hl => he fun i =>
            (Nat.dvd_lcm_right _ _).trans (hl i)
          simp [he, this]
      · symm
        refine Finset.sum_eq_zero fun e _ => ?_
        have : ¬ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i := fun hl => hd fun i =>
            (Nat.dvd_lcm_left _ _).trans (hl i)
        simp [this]
    · simp [hW]
  simp_rw [key, Finset.mul_sum, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_comm]

/-- **Entries of the sieve box are positive.** -/
private theorem pos_of_mem_sieveBox {k M : ℕ} {d : Fin k → ℕ} (hd : d ∈ sieveBox k M) (i : Fin k) :
    0 < d i := by
  have := Fintype.mem_piFinset.mp hd i
  exact (Finset.mem_Icc.mp this).1

/-- **Coprimality passes to factors.** If `∏ᵢ dᵢ` is coprime to `W`, so is each `dᵢ`. -/
private theorem coprime_factor_of_coprime_prod {k W : ℕ} {d : Fin k → ℕ}
    (hd : Nat.Coprime (∏ i, d i) W)
    (i : Fin k) : Nat.Coprime W (d i) :=
  (Nat.Coprime.coprime_dvd_left (Finset.dvd_prod_of_mem d (Finset.mem_univ i)) hd).symm

/-- The count in the sieve classes vanishes unless `d` and `e` are cross-coprime. -/
private theorem card_sieveClass_eq_zero {k W D N v₀ : ℕ} {h : Fin k → ℕ}
    (hinj : Function.Injective h)
    (hhD : ∀ i, h i ≤ D) (hWD : ∀ p, p.Prime → p ≤ D → p ∣ W) {d e : Fin k → ℕ}
    (hd : Nat.Coprime (∏ i, d i) W) {i j : Fin k} (hij : i ≠ j)
    (hde : ¬ Nat.Coprime (d i) (e j)) :
    #{n ∈ Ico N (2 * N) | n ≡ v₀ [MOD W] ∧ ∀ l, Nat.lcm (d l) (e l) ∣ n + h l} = 0 := by
  obtain ⟨p, hp, hpd, hpe⟩ := Nat.Prime.not_coprime_iff_dvd.mp hde
  have hpD : D < p := by
    by_contra hle
    have hpW := hWD p hp (by omega)
    have := Nat.Coprime.coprime_dvd_left (hpd.trans (Finset.dvd_prod_of_mem d
      (Finset.mem_univ i))) hd
    exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd this hpW)
  refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun n _ hn => ?_)
  have h1 : p ∣ n + h i := hpd.trans ((Nat.dvd_lcm_left _ _).trans (hn.2 i))
  have h2 : p ∣ n + h j := hpe.trans ((Nat.dvd_lcm_right _ _).trans (hn.2 j))
  exact false_of_prime_dvd_shifts (hinj.ne hij) (by linarith [hhD i]) (by linarith [hhD j]) h1 h2

/-- Cross-coprime squarefree tuples have pairwise coprime componentwise lcms, coprime to `W`. -/
private theorem lcm_pairwise_coprime {k : ℕ} {d e : Fin k → ℕ} (hd : Squarefree (∏ i, d i))
    (he : Squarefree (∏ i, e i)) (hcross : ∀ i j, i ≠ j → Nat.Coprime (d i) (e j)) :
    Pairwise (Function.onFun Nat.Coprime fun i => Nat.lcm (d i) (e i)) := by
  intro i j hij
  have h1 : Nat.Coprime (d i * e i) (d j * e j) :=
    Nat.coprime_mul_iff_left.mpr ⟨Nat.coprime_mul_iff_right.mpr
      ⟨coprime_apply_of_squarefree_prod hd hij, hcross i j hij⟩,
      Nat.coprime_mul_iff_right.mpr ⟨(hcross j i hij.symm).symm,
        coprime_apply_of_squarefree_prod he hij⟩⟩
  exact Nat.Coprime.coprime_dvd_left (Nat.lcm_dvd_mul _ _)
    (Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _) h1)

/-- **`W` is coprime to the componentwise lcms.** If `∏ dᵢ` and `∏ eᵢ` are coprime to `W`, so is
each `[dᵢ, eᵢ]`. -/
private theorem coprime_lcm_of_coprime_prod {k W : ℕ} {d e : Fin k → ℕ}
    (hd : Nat.Coprime (∏ i, d i) W)
    (he : Nat.Coprime (∏ i, e i) W) (i : Fin k) : Nat.Coprime W (Nat.lcm (d i) (e i)) :=
  Nat.Coprime.coprime_dvd_right (Nat.lcm_dvd_mul _ _)
    (Nat.Coprime.mul_right (coprime_factor_of_coprime_prod hd i)
      (coprime_factor_of_coprime_prod he i))

/-- The quadratic form of Maynard's expansion of `S₁`:
`Q₁(λ) = ∑_{d, e} λ_d λ_e / ∏ᵢ [dᵢ, eᵢ]` over `d, e ∈ [1, M]^k` with `(dᵢ, eⱼ) = 1` for `i ≠ j`
(Maynard, *Small gaps between primes*, arXiv:1311.4600v3, proof of Lemma 5.1). -/
noncomputable def sieveQ₁ (k M : ℕ) (lam : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ sieveBox k M, ∑ e ∈ sieveBox k M with ∀ i j, i ≠ j → Nat.Coprime (d i) (e j),
    lam d * lam e / ∏ i, (Nat.lcm (d i) (e i) : ℝ)

/-- **Maynard's `S₁` expansion.** With `λ` supported on squarefree products coprime to `W`, every
prime `p ≤ D` dividing `W`, injective shifts `hᵢ ≤ D`, `|∑_{N ≤ n < 2N} w(n) - (N/W) Q₁| ≤ ∑_{d,e}
|λ_d| |λ_e|`, where `Q₁` is the quadratic form `sieveQ₁` (Maynard, *Small gaps between primes*,
arXiv:1311.4600v3, Section 5), proof of Lemma 5.1. -/
theorem abs_sum_sieveWeight_sub_le {k M W D v₀ : ℕ} {h : Fin k → ℕ} {lam : (Fin k → ℕ) → ℝ}
    (hW : W ≠ 0) (hinj : Function.Injective h) (hhD : ∀ i, h i ≤ D)
    (hWD : ∀ p, p.Prime → p ≤ D → p ∣ W) (hlam : IsSieveSupported M W lam) (N : ℕ) :
    |∑ n ∈ Ico N (2 * N), sieveWeight M W v₀ h lam n - (N / W) * sieveQ₁ k M lam| ≤
      ∑ d ∈ sieveBox k M, ∑ e ∈ sieveBox k M, |lam d| * |lam e| := by
  have hS := sum_sieveWeight_mul M W v₀ h lam (Ico N (2 * N)) (fun _ => 1)
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at hS
  rw [hS, sieveQ₁, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hdB => ?_)
  rw [Finset.mul_sum, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e heB => ?_)
  by_cases h0 : lam d = 0 ∨ lam e = 0
  · rcases h0 with h0 | h0 <;> simp [h0]
  push Not at h0
  obtain ⟨-, hdsq, hdW, -⟩ := hlam d h0.1
  obtain ⟨-, hesq, heW, -⟩ := hlam e h0.2
  split_ifs with hcross
  · have hc := abs_card_sieveClass_sub_le N W v₀ (fun i => Nat.lcm (d i) (e i)) h hW
      (fun i => Nat.lcm_ne_zero (pos_of_mem_sieveBox hdB i).ne' (pos_of_mem_sieveBox heB i).ne')
      (coprime_lcm_of_coprime_prod hdW heW) (lcm_pairwise_coprime hdsq hesq hcross)
    have heq : lam d * lam e * (#{n ∈ Ico N (2 * N) | n ≡ v₀ [MOD W] ∧
        ∀ i, Nat.lcm (d i) (e i) ∣ n + h i} : ℝ) - N / W * (lam d * lam e /
          ∏ i, (Nat.lcm (d i) (e i) : ℝ)) = lam d * lam e *
        ((#{n ∈ Ico N (2 * N) | n ≡ v₀ [MOD W] ∧ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i} : ℝ) -
          N / (W * ∏ i, Nat.lcm (d i) (e i) : ℕ)) := by
      push_cast
      have : (∏ i, (Nat.lcm (d i) (e i) : ℝ)) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => by
        exact_mod_cast
          Nat.lcm_ne_zero (pos_of_mem_sieveBox hdB i).ne' (pos_of_mem_sieveBox heB i).ne'
      have hW' : (W : ℝ) ≠ 0 := by exact_mod_cast hW
      field_simp
    rw [heq, abs_mul, abs_mul]
    exact mul_le_of_le_one_right (by positivity) hc
  · push Not at hcross
    obtain ⟨i, j, hij, hde⟩ := hcross
    rw [card_sieveClass_eq_zero hinj hhD hWD hdW hij hde]
    simp only [CharP.cast_eq_zero, mul_zero, sub_zero, abs_zero]
    positivity
/-- **Euler's totient of a product of pairwise coprime numbers** is the product of the totients. -/
theorem totient_prod_of_pairwise {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j)) :
    Nat.totient (∏ i ∈ s, f i) = ∏ i ∈ s, Nat.totient (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Nat.totient_mul, ih]
    · exact fun i hi j hj hij => hf i (Finset.mem_insert_of_mem hi) j
        (Finset.mem_insert_of_mem hj) hij
    · exact Nat.Coprime.prod_right fun i hi => hf a (Finset.mem_insert_self a s) i
        (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))

/-- **`2^ω(n) ≤ n`** for `n ≠ 0`. -/
private theorem two_pow_card_primeFactors_le {n : ℕ}
    (hn : n ≠ 0) : 2 ^ n.primeFactors.card ≤ n := by
  calc 2 ^ n.primeFactors.card = ∏ _p ∈ n.primeFactors, 2 := by rw [Finset.prod_const]
    _ ≤ ∏ p ∈ n.primeFactors, p := Finset.prod_le_prod fun p hp =>
        (Nat.prime_of_mem_primeFactors hp).two_le
    _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n)

/-- **`ω(n) ≤ log₂ n`** for `n ≠ 0`. -/
private theorem card_primeFactors_le_log {n : ℕ} (hn : n ≠ 0) : n.primeFactors.card ≤ Nat.log 2 n :=
  Nat.le_log_of_pow_le (by norm_num) (two_pow_card_primeFactors_le hn)

/-- The largest shifted discrepancy `|shiftDisc N h q a|` over the reduced residues `a mod q`. -/
noncomputable def shiftDiscMax (N h q : ℕ) : ℝ :=
  ⨆ a : {a : Fin q // Nat.Coprime a q}, |shiftDisc N h q a|

/-- **The shifted discrepancy depends only on the residue `a mod q`.** -/
private theorem shiftDisc_mod (N h q a : ℕ) : shiftDisc N h q (a % q) = shiftDisc N h q a := by
  simp [shiftDisc]

/-- **A reduced residue class is bounded by the maximal discrepancy.** For `q > 0` and `a` coprime
to `q`, `|Δ(a mod q)| ≤ max_{(b, q) = 1} |Δ(b mod q)|`. -/
private theorem abs_shiftDisc_le_shiftDiscMax {N h q a : ℕ} (hq : 0 < q) (ha : Nat.Coprime a q) :
    |shiftDisc N h q a| ≤ shiftDiscMax N h q := by
  have hcop : Nat.Coprime (a % q) q := (ZMod.coprime_mod_iff_coprime a q).mpr ha
  rw [← shiftDisc_mod]
  exact Finite.le_ciSup (fun a : {a : Fin q // Nat.Coprime a q} => |shiftDisc N h q a|)
    ⟨⟨a % q, Nat.mod_lt a hq⟩, hcop⟩

/-- **The maximal shifted discrepancy is nonnegative.** -/
theorem shiftDiscMax_nonneg (N h q : ℕ) : 0 ≤ shiftDiscMax N h q := by
  unfold shiftDiscMax
  rcases isEmpty_or_nonempty {a : Fin q // Nat.Coprime a q} with hE | hE
  · simp
  · obtain ⟨a⟩ := hE
    exact (abs_nonneg _).trans (Finite.le_ciSup (fun a : {a : Fin q // Nat.Coprime a q} =>
      |shiftDisc N h q a|) a)

private theorem lt_of_prime_dvd_lcm {k W D : ℕ} (hWD : ∀ p, p.Prime → p ≤ D → p ∣ W)
    {d e : Fin k → ℕ} (hdW : Nat.Coprime (∏ i, d i) W) (heW : Nat.Coprime (∏ i, e i) W)
    {p : ℕ} (hp : p.Prime) {i : Fin k} (hpi : p ∣ Nat.lcm (d i) (e i)) : D < p := by
  by_contra hle
  have hpW := hWD p hp (by omega)
  rcases (Nat.Prime.dvd_mul hp).mp (hpi.trans (Nat.lcm_dvd_mul _ _)) with hpd | hpe
  · exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left
      (hpd.trans (Finset.dvd_prod_of_mem d (Finset.mem_univ i))) hdW) hpW)
  · exact hp.one_lt.ne' (Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left
      (hpe.trans (Finset.dvd_prod_of_mem e (Finset.mem_univ i))) heW) hpW)

/-- On a cross-coprime pair with `d_m = e_m = 1`, the sieve class is one reduced residue class
for `n + h_m` modulo `q = W ∏ [d_i, e_i]`. -/
private theorem exists_reduced_class {k W D v₀ : ℕ} {h : Fin k → ℕ} (hW : W ≠ 0)
    (hinj : Function.Injective h) (hhD : ∀ i, h i ≤ D) (hWD : ∀ p, p.Prime → p ≤ D → p ∣ W)
    (hv₀ : ∀ i, Nat.Coprime (v₀ + h i) W) {d e : Fin k → ℕ} (hd0 : ∀ i, d i ≠ 0)
    (he0 : ∀ i, e i ≠ 0) (hdsq : Squarefree (∏ i, d i)) (hesq : Squarefree (∏ i, e i))
    (hdW : Nat.Coprime (∏ i, d i) W) (heW : Nat.Coprime (∏ i, e i) W)
    (hcross : ∀ i j, i ≠ j → Nat.Coprime (d i) (e j)) (m : Fin k) (hdm : d m = 1)
    (hem : e m = 1) :
    ∃ a, Nat.Coprime a (W * ∏ i, Nat.lcm (d i) (e i)) ∧ ∀ n,
      (n ≡ v₀ [MOD W] ∧ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i) ↔
        (n + h m) % (W * ∏ i, Nat.lcm (d i) (e i)) = a % (W * ∏ i, Nat.lcm (d i) (e i)) := by
  obtain ⟨b, hb⟩ := exists_sieveClass W v₀ (fun i => Nat.lcm (d i) (e i)) h hW
    (fun i => Nat.lcm_ne_zero (hd0 i) (he0 i)) (coprime_lcm_of_coprime_prod hdW heW)
    (lcm_pairwise_coprime hdsq hesq hcross)
  refine ⟨b + h m, ?_, fun n => ?_⟩
  · obtain ⟨hbW, hbL⟩ := (hb b).mpr (Nat.ModEq.refl b)
    refine Nat.Coprime.mul_right ?_ (Nat.Coprime.prod_right fun i _ => ?_)
    · have := (Nat.ModEq.add_right (h m) hbW).gcd_eq
      exact this.trans (hv₀ m)
    · by_cases him : i = m
      · subst him; simp [hdm, hem]
      refine Nat.coprime_of_dvd fun p hp hp1 hp2 => ?_
      have hpD := lt_of_prime_dvd_lcm hWD hdW heW hp hp2
      exact false_of_prime_dvd_shifts (hinj.ne him) (by linarith [hhD i]) (by linarith [hhD m])
        (hp2.trans (hbL i)) hp1
  · rw [hb n]
    exact ⟨fun h1 => Nat.ModEq.add_right (h m) h1, fun h1 => Nat.ModEq.add_right_cancel' (h m) h1⟩

/-- **Shifted prime powers sharing a factor with `q`.** For `q ≠ 0`, `∑_{N ≤ n < 2N, (n + h, q) > 1}
Λ(n + h) ≤ ω(q) ⌊log₂ (2N + h)⌋ log (2N + h)`. -/
private theorem sum_shift_vonMangoldt_not_coprime_le (N h q : ℕ) (hq : q ≠ 0) :
    ∑ n ∈ Ico N (2 * N) with ¬ Nat.Coprime (n + h) q, ArithmeticFunction.vonMangoldt (n + h) ≤
      (q.primeFactors.card * Nat.log 2 (2 * N + h) : ℕ) * Real.log (2 * N + h : ℕ) := by
  have := sum_vonMangoldt_not_coprime_le ((Ico N (2 * N)).map (addRightEmbedding h)) q
    (2 * N + h) hq (by
      intro x hx
      simp only [Finset.mem_map, Finset.mem_Ico, addRightEmbedding_apply] at hx
      obtain ⟨n, hn, rfl⟩ := hx
      omega)
  rw [Finset.filter_map, Finset.sum_map] at this
  simpa [Function.comp_def] using this

/-- **The product of componentwise lcms is at most `M²`** when `∏ dᵢ ≤ M` and `∏ eᵢ ≤ M`. -/
private theorem prod_lcm_le {k M : ℕ} {d e : Fin k → ℕ} (hd0 : ∀ i, d i ≠ 0) (he0 : ∀ i, e i ≠ 0)
    (hd : ∏ i, d i ≤ M) (he : ∏ i, e i ≤ M) :
    ∏ i, Nat.lcm (d i) (e i) ≤ M * M := by
  calc ∏ i, Nat.lcm (d i) (e i) ≤ ∏ i, (d i * e i) :=
        Finset.prod_le_prod fun i _ => Nat.le_of_dvd
          (Nat.mul_pos (Nat.pos_of_ne_zero (hd0 i)) (Nat.pos_of_ne_zero (he0 i)))
          (Nat.lcm_dvd_mul _ _)
    _ = (∏ i, d i) * ∏ i, e i := Finset.prod_mul_distrib
    _ ≤ M * M := Nat.mul_le_mul hd he

/-- The quadratic form of Maynard's expansion of `S₂^{(m)}`:
`Q₂(λ) = ∑_{d, e} λ_d λ_e / ∏ᵢ φ([dᵢ, eᵢ])` over `d, e ∈ [1, M]^k` with `d_m = e_m = 1` and
`(dᵢ, eⱼ) = 1` for `i ≠ j` (Maynard, *Small gaps between primes*, arXiv:1311.4600v3, proof of
Lemma 5.2). -/
noncomputable def sieveQ₂ (k M : ℕ) (m : Fin k) (lam : (Fin k → ℕ) → ℝ) : ℝ :=
  ∑ d ∈ sieveBox k M with d m = 1, ∑ e ∈ sieveBox k M with
    e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j),
      lam d * lam e / ∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ)

/-- **Maynard's `S₂^{(m)}` expansion with the von Mangoldt weight.** Under the hypotheses of
`abs_sum_sieveWeight_sub_le` and `(v₀ + hᵢ, W) = 1`, `∑_{N ≤ n < 2N} w(n) Λ(n + h_m)` equals `(T /
φ(W)) Q₂` up to `∑_{d,e} |λ_d| |λ_e| (Δ*(q_{d,e}) + B₀)`, where `T = ∑ Λ(n + h_m)`, `Q₂ = sieveQ₂`,
`Δ*` is the maximal shifted discrepancy modulo `q_{d,e} = W ∏ [dᵢ, eᵢ]` (only for cross-coprime
pairs with `d_m = e_m = 1`) and `B₀ = ⌊log₂ (W M²)⌋ ⌊log₂ (2N + h_m)⌋ log (2N + h_m)` (Maynard,
*Small gaps between primes*, arXiv:1311.4600v3, Section 5), proof of Lemma 5.2. -/
theorem abs_sum_sieveWeight_mul_vonMangoldt_sub_le {k M W D v₀ : ℕ} {h : Fin k → ℕ}
    {lam : (Fin k → ℕ) → ℝ} (hW : W ≠ 0) (hinj : Function.Injective h) (hhD : ∀ i, h i ≤ D)
    (hWD : ∀ p, p.Prime → p ≤ D → p ∣ W) (hv₀ : ∀ i, Nat.Coprime (v₀ + h i) W)
    (hlam : IsSieveSupported M W lam) (N : ℕ) (m : Fin k) :
    |∑ n ∈ Ico N (2 * N), sieveWeight M W v₀ h lam n * ArithmeticFunction.vonMangoldt (n + h m) -
        (∑ n ∈ Ico N (2 * N), ArithmeticFunction.vonMangoldt (n + h m)) / Nat.totient W *
          sieveQ₂ k M m lam| ≤
      ∑ d ∈ sieveBox k M, ∑ e ∈ sieveBox k M, |lam d| * |lam e| *
        ((if d m = 1 ∧ e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j) then
            shiftDiscMax N (h m) (W * ∏ i, Nat.lcm (d i) (e i)) else 0) +
          (Nat.log 2 (W * M * M) * Nat.log 2 (2 * N + h m) : ℕ) * Real.log (2 * N + h m : ℕ)) := by
  set T := ∑ n ∈ Ico N (2 * N), ArithmeticFunction.vonMangoldt (n + h m) with hT
  set B : ℝ := (Nat.log 2 (W * M * M) * Nat.log 2 (2 * N + h m) : ℕ) *
    Real.log (2 * N + h m : ℕ) with hB
  have hB0 : 0 ≤ B := by rw [hB]; exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _)
  have hW1 : 1 ≤ W := Nat.one_le_iff_ne_zero.mpr hW
  have hQ : T / Nat.totient W * sieveQ₂ k M m lam = ∑ d ∈ sieveBox k M, ∑ e ∈ sieveBox k M,
      if d m = 1 ∧ e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j) then
        T / Nat.totient W * (lam d * lam e / ∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ))
      else 0 := by
    rw [sieveQ₂, Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d _ => ?_
    split_ifs with hdm
    · rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e _ => ?_
      by_cases he : e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j)
      · simp [he, hdm]
      · rw [ite_eq_right he, ite_eq_right (fun h' => he h'.2)]
    · symm
      exact Finset.sum_eq_zero fun e _ => ite_eq_right fun h' => hdm h'.1
  rw [sum_sieveWeight_mul, hQ, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d hdB => ?_)
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e heB => ?_)
  have hR0 : 0 ≤ |lam d| * |lam e| *
      ((if d m = 1 ∧ e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j) then
            shiftDiscMax N (h m) (W * ∏ i, Nat.lcm (d i) (e i)) else 0) + B) :=
    mul_nonneg (by positivity) (add_nonneg (by split_ifs <;> simp [shiftDiscMax_nonneg]) hB0)
  by_cases h0 : lam d = 0 ∨ lam e = 0
  · rcases h0 with h0 | h0 <;> simp [h0]
  push Not at h0
  obtain ⟨-, hdsq, hdW, hdM⟩ := hlam d h0.1
  obtain ⟨-, hesq, heW, heM⟩ := hlam e h0.2
  have hd0 : ∀ i, d i ≠ 0 := fun i => (pos_of_mem_sieveBox hdB i).ne'
  have he0 : ∀ i, e i ≠ 0 := fun i => (pos_of_mem_sieveBox heB i).ne'
  set S := ∑ n ∈ Ico N (2 * N) with n ≡ v₀ [MOD W] ∧ ∀ i, Nat.lcm (d i) (e i) ∣ n + h i,
    ArithmeticFunction.vonMangoldt (n + h m) with hS
  have hSnn : 0 ≤ S := Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg
  have hlog : ∀ q, q ≠ 0 → q ≤ W * M * M →
      (q.primeFactors.card * Nat.log 2 (2 * N + h m) : ℕ) * Real.log (2 * N + h m : ℕ) ≤ B := by
    intro q hq hqM
    refine mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg _)
    exact_mod_cast Nat.mul_le_mul_right _ ((card_primeFactors_le_log hq).trans
      (Nat.log_mono_right hqM))
  by_cases hcross : ∀ i j, i ≠ j → Nat.Coprime (d i) (e j)
  · by_cases hgood : d m = 1 ∧ e m = 1
    · rw [ite_eq_left ⟨hgood.1, hgood.2, hcross⟩, ite_eq_left ⟨hgood.1, hgood.2, hcross⟩]
      set q := W * ∏ i, Nat.lcm (d i) (e i) with hq
      have hq0 : q ≠ 0 := mul_ne_zero hW (Finset.prod_ne_zero_iff.mpr fun i _ =>
        Nat.lcm_ne_zero (hd0 i) (he0 i))
      have hqM : q ≤ W * M * M := by
        rw [hq, mul_assoc]; exact Nat.mul_le_mul_left _ (prod_lcm_le hd0 he0 hdM heM)
      obtain ⟨a, ha, hclass⟩ := exists_reduced_class hW hinj hhD hWD hv₀ hd0 he0 hdsq hesq
        hdW heW hcross m hgood.1 hgood.2
      have hSeq : S = shiftDisc N (h m) q a + (1 / (Nat.totient q : ℝ)) *
          ∑ n ∈ Ico N (2 * N) with Nat.Coprime (n + h m) q,
            ArithmeticFunction.vonMangoldt (n + h m) := by
        rw [shiftDisc, hS]
        simp_rw [hclass]
        ring
      have hφ : (Nat.totient q : ℝ) =
          Nat.totient W * ∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ) := by
        rw [hq, Nat.totient_mul (Nat.Coprime.prod_right fun i _ =>
          coprime_lcm_of_coprime_prod hdW heW i), totient_prod_of_pairwise]
        · push_cast; rfl
        · exact fun i _ j _ hij => lcm_pairwise_coprime hdsq hesq hcross hij
      have hφpos : (1 : ℝ) ≤ Nat.totient q := by
        exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hq0)
      have hTsplit := Finset.sum_filter_add_sum_filter_not (Ico N (2 * N))
        (fun n => Nat.Coprime (n + h m) q) (fun n => ArithmeticFunction.vonMangoldt (n + h m))
      set Tc := ∑ n ∈ Ico N (2 * N) with Nat.Coprime (n + h m) q,
        ArithmeticFunction.vonMangoldt (n + h m)
      set Tn := ∑ n ∈ Ico N (2 * N) with ¬ Nat.Coprime (n + h m) q,
        ArithmeticFunction.vonMangoldt (n + h m)
      have hTn0 : 0 ≤ Tn := Finset.sum_nonneg fun n _ => ArithmeticFunction.vonMangoldt_nonneg
      have hTnB : Tn ≤ B := (sum_shift_vonMangoldt_not_coprime_le N (h m) q hq0).trans
        (hlog q hq0 hqM)
      have hexpr : lam d * lam e * S - T / Nat.totient W * (lam d * lam e /
          ∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ)) =
          lam d * lam e * (shiftDisc N (h m) q a - Tn / Nat.totient q) := by
        have hTT : T = Tc + Tn := hTsplit.symm
        rw [hSeq, hTT]
        have hne : (Nat.totient q : ℝ) ≠ 0 := by linarith
        rw [hφ] at hne ⊢
        have hW' : (Nat.totient W : ℝ) ≠ 0 := left_ne_zero_of_mul hne
        have hP : (∏ i, (Nat.totient (Nat.lcm (d i) (e i)) : ℝ)) ≠ 0 := right_ne_zero_of_mul hne
        field_simp
        ring
      rw [hexpr, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (abs_sub _ _).trans (add_le_add (abs_shiftDisc_le_shiftDiscMax
        (Nat.pos_of_ne_zero hq0) ha) ?_)
      rw [abs_of_nonneg (div_nonneg hTn0 (by linarith))]
      exact (div_le_self hTn0 hφpos).trans hTnB
    · rw [ite_eq_right (fun h' => hgood ⟨h'.1, h'.2.1⟩), sub_zero, abs_mul, abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [abs_of_nonneg hSnn, ite_eq_right (fun h' => hgood ⟨h'.1, h'.2.1⟩), zero_add]
      set ℓ := Nat.lcm (d m) (e m) with hℓ
      have hℓ1 : ℓ ≠ 1 := by
        rw [hℓ, Ne, Nat.lcm_eq_one_iff]; exact hgood
      have hℓ0 : ℓ ≠ 0 := Nat.lcm_ne_zero (hd0 m) (he0 m)
      have hℓM : ℓ ≤ W * M * M := by
        have h1 : ℓ ≤ d m * e m := Nat.le_of_dvd (Nat.mul_pos (Nat.pos_of_ne_zero (hd0 m))
          (Nat.pos_of_ne_zero (he0 m))) (Nat.lcm_dvd_mul _ _)
        have h2 : d m ≤ M := (Nat.le_of_dvd (Finset.prod_pos fun i _ =>
          Nat.pos_of_ne_zero (hd0 i)) (Finset.dvd_prod_of_mem d (Finset.mem_univ m))).trans hdM
        have h3 : e m ≤ M := (Nat.le_of_dvd (Finset.prod_pos fun i _ =>
          Nat.pos_of_ne_zero (he0 i)) (Finset.dvd_prod_of_mem e (Finset.mem_univ m))).trans heM
        calc ℓ ≤ d m * e m := h1
          _ ≤ M * M := Nat.mul_le_mul h2 h3
          _ ≤ W * M * M := by rw [mul_assoc]; exact Nat.le_mul_of_pos_left _ hW1
      refine le_trans ?_ ((sum_shift_vonMangoldt_not_coprime_le N (h m) ℓ hℓ0).trans
        (hlog ℓ hℓ0 hℓM))
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ =>
        ArithmeticFunction.vonMangoldt_nonneg
      intro n hn
      simp only [Finset.mem_filter] at hn ⊢
      refine ⟨hn.1, fun hcop => hℓ1 ?_⟩
      exact Nat.Coprime.eq_one_of_dvd hcop.symm (hn.2.2 m)
  · rw [ite_eq_right (fun h' => hcross h'.2.2), sub_zero]
    push Not at hcross
    obtain ⟨i, j, hij, hde⟩ := hcross
    have hempty := card_sieveClass_eq_zero (N := N) (v₀ := v₀) hinj hhD hWD hdW hij hde
    rw [Finset.card_eq_zero] at hempty
    rw [hS, hempty, Finset.sum_empty, mul_zero, abs_zero]
    exact hR0

/-- **Size of the sieve sum.** If `|λ_d| ≤ λ_max`, then `|∑_{dᵢ ∣ n + hᵢ} λ_d| ≤ λ_max ∏ᵢ τ(n +
hᵢ)`. -/
private theorem abs_sieveSum_le {k M : ℕ} (h : Fin k → ℕ) (lam : (Fin k → ℕ) → ℝ) (lamMax : ℝ)
    (hlam : ∀ d, |lam d| ≤ lamMax) (n : ℕ) (hn : ∀ i, n + h i ≠ 0) :
    |sieveSum M h lam n| ≤ lamMax * ∏ i, ((n + h i).divisors.card : ℝ) := by
  have h0 : 0 ≤ lamMax := (abs_nonneg _).trans (hlam 0)
  unfold sieveSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsub : {d ∈ sieveBox k M | ∀ i, d i ∣ n + h i} ⊆
      Fintype.piFinset fun i => (n + h i).divisors := by
    intro d hd
    simp only [Finset.mem_filter] at hd
    exact Fintype.mem_piFinset.mpr fun i => Nat.mem_divisors.mpr ⟨hd.2 i, hn i⟩
  calc ∑ d ∈ sieveBox k M with ∀ i, d i ∣ n + h i, |lam d|
      ≤ ∑ d ∈ sieveBox k M with ∀ i, d i ∣ n + h i, lamMax := Finset.sum_le_sum fun d _ => hlam d
    _ = #{d ∈ sieveBox k M | ∀ i, d i ∣ n + h i} * lamMax := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Fintype.piFinset fun i => (n + h i).divisors).card * lamMax :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hsub) h0
    _ = lamMax * ∏ i, ((n + h i).divisors.card : ℝ) := by
        rw [Fintype.card_piFinset]; push_cast; ring

/-- **Maynard's sieve weight is nonnegative.** -/
theorem sieveWeight_nonneg (M W v₀ : ℕ) {k : ℕ} (h : Fin k → ℕ) (lam : (Fin k → ℕ) → ℝ)
    (n : ℕ) : 0 ≤ sieveWeight M W v₀ h lam n := by
  unfold sieveWeight; split_ifs <;> positivity

/-- **Size of the sieve weight.** If `|λ_d| ≤ λ_max`, then `w(n) ≤ (λ_max ∏ᵢ τ(n + hᵢ))²`. -/
theorem sieveWeight_le {k M W v₀ : ℕ} (h : Fin k → ℕ) (lam : (Fin k → ℕ) → ℝ) (lamMax : ℝ)
    (hlam : ∀ d, |lam d| ≤ lamMax) (n : ℕ) (hn : ∀ i, n + h i ≠ 0) :
    sieveWeight M W v₀ h lam n ≤ (lamMax * ∏ i, ((n + h i).divisors.card : ℝ)) ^ 2 := by
  unfold sieveWeight
  split_ifs
  · rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sieveSum_le h lam lamMax hlam n hn) 2
  · positivity

/-- Primes in a shifted dyadic range: `log N · 1_ℙ(n + h) ≤ Λ(n + h)`, and
`Λ(n + h) ≤ log(2N + h) (1_ℙ(n + h) + 1_{proper prime power}(n + h))` for `N ≤ n < 2N`. -/
theorem log_mul_indicator_prime_le_vonMangoldt {N n h : ℕ} (hN : N ≤ n) :
    Real.log N * (if (n + h).Prime then 1 else 0) ≤ ArithmeticFunction.vonMangoldt (n + h) := by
  split_ifs with hp
  · rw [mul_one, ArithmeticFunction.vonMangoldt_apply_prime hp]
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · simp only [h0, Nat.cast_zero, Real.log_zero]
      exact_mod_cast Real.log_natCast_nonneg (n + h)
    exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast (by omega : N ≤ n + h))
  · rw [mul_zero]; exact ArithmeticFunction.vonMangoldt_nonneg

/-- **The von Mangoldt function on a shifted dyadic range.** For `n < 2N`, `Λ(n + h) ≤ log (2N + h)
(1_ℙ(n + h) + 1_{proper prime power}(n + h))`. -/
theorem vonMangoldt_le_log_mul_indicator {N n h : ℕ} (hn : n < 2 * N) :
    ArithmeticFunction.vonMangoldt (n + h) ≤ Real.log (2 * N + h : ℕ) *
      ((if (n + h).Prime then 1 else 0) +
        (if IsPrimePow (n + h) ∧ ¬ (n + h).Prime then 1 else 0)) := by
  have hlog : ArithmeticFunction.vonMangoldt (n + h) ≤ Real.log (2 * N + h : ℕ) := by
    refine ArithmeticFunction.vonMangoldt_le_log.trans ?_
    rcases Nat.eq_zero_or_pos (n + h) with h0 | h0
    · rw [h0]; simp only [Nat.cast_zero, Real.log_zero]
      exact Real.log_natCast_nonneg _
    exact Real.log_le_log (by exact_mod_cast h0) (by exact_mod_cast (by omega : n + h ≤ 2 * N + h))
  by_cases hp : (n + h).Prime
  · simp only [hp, ite_true, not_true, and_false, ite_false, add_zero, mul_one]
    exact hlog
  · by_cases hpp : IsPrimePow (n + h)
    · simp only [hp, hpp, ite_false, not_false_eq_true, and_self, ite_true, zero_add, mul_one]
      exact hlog
    · rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hpp]
      simp [hp, hpp]

/-- The number of `d ∈ [1, M]^k` with `∏ d_i ≤ M` is at most `M (1 + log M)^k`. -/
theorem card_sieveBox_prod_le {k M : ℕ} :
    (#{d ∈ sieveBox k M | ∏ i, d i ≤ M} : ℝ) ≤ M * (1 + Real.log M) ^ k := by
  have hind : ∀ d ∈ sieveBox k M, (if ∏ i, d i ≤ M then (1 : ℝ) else 0) ≤
      M * ∏ i, (1 / (d i : ℝ)) := by
    intro d hd
    have hpos : ∀ i, (0 : ℝ) < d i := fun i => by exact_mod_cast pos_of_mem_sieveBox hd i
    have hprod : ∏ i, (1 / (d i : ℝ)) = 1 / ∏ i, (d i : ℝ) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
    split_ifs with hle
    · rw [hprod, mul_one_div, le_div_iff₀ (Finset.prod_pos fun i _ => hpos i), one_mul]
      exact_mod_cast hle
    · rw [hprod]; positivity
  calc (#{d ∈ sieveBox k M | ∏ i, d i ≤ M} : ℝ)
      = ∑ d ∈ sieveBox k M, (if ∏ i, d i ≤ M then (1 : ℝ) else 0) := by
        rw [Finset.sum_boole]
    _ ≤ ∑ d ∈ sieveBox k M, (M : ℝ) * ∏ i, (1 / (d i : ℝ)) := Finset.sum_le_sum hind
    _ = M * ∏ _i : Fin k, ∑ u ∈ Finset.Icc 1 M, (1 / (u : ℝ)) := by
        rw [← Finset.mul_sum, sieveBox]
        congr 1
        exact (Finset.prod_univ_sum (fun _ : Fin k => Finset.Icc 1 M)
          (fun _ u => 1 / (u : ℝ))).symm
    _ ≤ M * (1 + Real.log M) ^ k := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ =>
          by positivity) ?_ k) (Nat.cast_nonneg _)
        have := harmonic_le_one_add_log M
        rw [harmonic_eq_sum_Icc] at this
        push_cast at this
        simpa [one_div] using this
/-- **The lcm of two squarefree numbers is squarefree.** -/
private theorem squarefree_lcm {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b) :
    Squarefree (Nat.lcm a b) := by
  have ha0 : a ≠ 0 := ha.ne_zero
  have hb0 : b ≠ 0 := hb.ne_zero
  rw [Nat.squarefree_iff_factorization_le_one (Nat.lcm_ne_zero ha0 hb0),
    Nat.factorization_lcm ha0 hb0]
  intro p
  rw [Finsupp.sup_apply]
  exact sup_le ((Nat.squarefree_iff_factorization_le_one ha0).mp ha p)
    ((Nat.squarefree_iff_factorization_le_one hb0).mp hb p)

/-- **From pairs of divisor tuples to moduli.** If `|λ| ≤ λ_max` and `f ≥ 0`, the sum over
cross-coprime supported pairs `(d, e)` with `d_m = e_m = 1` of `|λ_d||λ_e| f(W ∏ [dᵢ, eᵢ])` is at
most `λ_max² ∑_{q ≤ W M²} μ(q)² τ(q)^{2k} f(q)` (Maynard, *Small gaps between primes*,
arXiv:1311.4600v3, Section 5), proof of Lemma 5.2. -/
theorem sum_good_pairs_le {k M W : ℕ} (hW : W ≠ 0) (hWsq : Squarefree W)
    {lam : (Fin k → ℕ) → ℝ} (hlam : IsSieveSupported M W lam) (lamMax : ℝ)
    (hlamMax : ∀ d, |lam d| ≤ lamMax) (m : Fin k) (f : ℕ → ℝ) (hf : ∀ q, 0 ≤ f q) :
    ∑ d ∈ sieveBox k M, ∑ e ∈ sieveBox k M, |lam d| * |lam e| *
        (if d m = 1 ∧ e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j) then
          f (W * ∏ i, Nat.lcm (d i) (e i)) else 0) ≤
      lamMax ^ 2 * ∑ q ∈ Finset.Icc 1 (W * M * M),
        ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 * (q.divisors.card : ℝ) ^ (2 * k) * f q := by
  classical
  have hlam0 : 0 ≤ lamMax := (abs_nonneg _).trans (hlamMax 0)
  set qf : (Fin k → ℕ) × (Fin k → ℕ) → ℕ := fun p => W * ∏ i, Nat.lcm (p.1 i) (p.2 i)
  set good : (Fin k → ℕ) × (Fin k → ℕ) → Prop := fun p =>
    lam p.1 ≠ 0 ∧ lam p.2 ≠ 0 ∧ p.1 m = 1 ∧ p.2 m = 1 ∧
      ∀ i j, i ≠ j → Nat.Coprime (p.1 i) (p.2 j)
  set P := (sieveBox k M ×ˢ sieveBox k M).filter good
  have hstep1 : ∑ d ∈ sieveBox k M, ∑ e ∈ sieveBox k M, |lam d| * |lam e| *
        (if d m = 1 ∧ e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j) then
          f (W * ∏ i, Nat.lcm (d i) (e i)) else 0) ≤ ∑ p ∈ P, lamMax ^ 2 * f (qf p) := by
    rw [← Finset.sum_product' (f := fun d e => |lam d| * |lam e| *
        (if d m = 1 ∧ e m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (d i) (e j) then
          f (W * ∏ i, Nat.lcm (d i) (e i)) else 0)), Finset.sum_filter]
    refine Finset.sum_le_sum fun p _ => ?_
    by_cases hp : good p
    · rw [ite_eq_left hp, ite_eq_left hp.2.2]
      rw [sq]
      exact mul_le_mul_of_nonneg_right (mul_le_mul (hlamMax _) (hlamMax _) (abs_nonneg _) hlam0)
        (hf _)
    · rw [ite_eq_right hp]
      by_cases h1 : lam p.1 = 0
      · simp [h1]
      by_cases h2 : lam p.2 = 0
      · simp [h2]
      have : ¬ (p.1 m = 1 ∧ p.2 m = 1 ∧ ∀ i j, i ≠ j → Nat.Coprime (p.1 i) (p.2 j)) :=
        fun h' => hp ⟨h1, h2, h'⟩
      rw [ite_eq_right this, mul_zero]
  refine hstep1.trans ?_
  rw [← Finset.mul_sum, Finset.sum_comp (fun q => f q) qf]
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  have himage : ∀ q ∈ P.image qf, q ∈ Finset.Icc 1 (W * M * M) ∧ Squarefree q ∧
      #{p ∈ P | qf p = q} ≤ q.divisors.card ^ (2 * k) := by
    intro q hq
    obtain ⟨p, hpP, rfl⟩ := Finset.mem_image.mp hq
    simp only [P, Finset.mem_filter, Finset.mem_product] at hpP
    obtain ⟨⟨hdB, heB⟩, h1, h2, hdm, hem, hcross⟩ := hpP
    obtain ⟨-, hdsq, hdW, hdM⟩ := hlam p.1 h1
    obtain ⟨-, hesq, heW, heM⟩ := hlam p.2 h2
    have hd0 : ∀ i, p.1 i ≠ 0 := fun i => (pos_of_mem_sieveBox hdB i).ne'
    have he0 : ∀ i, p.2 i ≠ 0 := fun i => (pos_of_mem_sieveBox heB i).ne'
    have hq0 : qf p ≠ 0 := mul_ne_zero hW (Finset.prod_ne_zero_iff.mpr fun i _ =>
      Nat.lcm_ne_zero (hd0 i) (he0 i))
    refine ⟨Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr hq0, ?_⟩, ?_, ?_⟩
    · change W * _ ≤ W * M * M
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ (prod_lcm_le hd0 he0 hdM heM)
    · refine Nat.squarefree_mul_iff.mpr ⟨Nat.Coprime.prod_right fun i _ =>
        coprime_lcm_of_coprime_prod hdW heW i, hWsq, ?_⟩
      refine Finset.squarefree_prod_of_pairwise_isCoprime ?_ fun i _ => ?_
      · intro i _ j _ hij
        exact (Nat.coprime_iff_isRelPrime.mp (lcm_pairwise_coprime hdsq hesq hcross hij))
      · exact squarefree_lcm (Squarefree.squarefree_of_dvd (Finset.dvd_prod_of_mem _
          (Finset.mem_univ i)) hdsq) (Squarefree.squarefree_of_dvd (Finset.dvd_prod_of_mem _
          (Finset.mem_univ i)) hesq)
    · have hsub : {p' ∈ P | qf p' = qf p} ⊆ (Fintype.piFinset fun _ => (qf p).divisors) ×ˢ
          (Fintype.piFinset fun _ => (qf p).divisors) := by
        intro p' hp'
        simp only [Finset.mem_filter] at hp'
        obtain ⟨hp'P, hq'⟩ := hp'
        simp only [P, Finset.mem_filter, Finset.mem_product] at hp'P
        have hl : ∀ i, Nat.lcm (p'.1 i) (p'.2 i) ∣ qf p := fun i => by
          rw [← hq']
          exact Dvd.dvd.trans (Finset.dvd_prod_of_mem (fun i => Nat.lcm (p'.1 i) (p'.2 i))
            (Finset.mem_univ i)) (Dvd.intro_left W rfl)
        simp only [Finset.mem_product, Fintype.mem_piFinset, Nat.mem_divisors]
        exact ⟨fun i => ⟨(Nat.dvd_lcm_left _ _).trans (hl i), hq0⟩,
          fun i => ⟨(Nat.dvd_lcm_right _ _).trans (hl i), hq0⟩⟩
      refine (Finset.card_le_card hsub).trans_eq ?_
      rw [Finset.card_product, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, ← pow_add, two_mul]
  calc ∑ q ∈ P.image qf, #{p ∈ P | qf p = q} • f q
      ≤ ∑ q ∈ P.image qf, ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
          (q.divisors.card : ℝ) ^ (2 * k) * f q := by
        refine Finset.sum_le_sum fun q hq => ?_
        obtain ⟨-, hsq, hcard⟩ := himage q hq
        rw [moebius_sq_real_of_squarefree hsq, one_mul, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (hf q)
    _ ≤ ∑ q ∈ Finset.Icc 1 (W * M * M), ((ArithmeticFunction.moebius q : ℤ) : ℝ) ^ 2 *
          (q.divisors.card : ℝ) ^ (2 * k) * f q := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => (himage q hq).1) ?_
        intro q _ _
        exact mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity)) (hf q)

/-- **The maximal shifted discrepancy is attained.** There is a choice of residues `a(q)` coprime to
`q` with `Δ*(q) = |Δ(a(q) mod q)|` for every `q > 0`. -/
theorem exists_shiftDiscMax_eq (N h : ℕ) : ∃ a : ℕ → ℕ, (∀ q, Nat.Coprime (a q) q) ∧
    ∀ q, 0 < q → shiftDiscMax N h q = |shiftDisc N h q (a q)| := by
  have hne : ∀ q, 0 < q → Nonempty {a : Fin q // Nat.Coprime a q} := by
    intro q hq
    rcases Nat.lt_or_ge q 2 with h2 | h2
    · have : q = 1 := by omega
      subst this
      exact ⟨⟨⟨0, by norm_num⟩, by norm_num⟩⟩
    · exact ⟨⟨⟨1, h2⟩, Nat.coprime_one_left q⟩⟩
  have hmax : ∀ q, 0 < q → ∃ a : ℕ, Nat.Coprime a q ∧ shiftDiscMax N h q = |shiftDisc N h q a| := by
    intro q hq
    have := hne q hq
    obtain ⟨⟨a, ha⟩, hmax⟩ := exists_eq_ciSup_of_finite
      (f := fun a : {a : Fin q // Nat.Coprime a q} =>
      |shiftDisc N h q a|)
    exact ⟨a, ha, by rw [shiftDiscMax, ← hmax]⟩
  classical
  refine ⟨fun q => if hq : 0 < q then (hmax q hq).choose else 1, fun q => ?_, fun q hq => ?_⟩
  · by_cases hq : 0 < q
    · simp only [hq, dite_true]; exact (hmax q hq).choose_spec.1
    · simp only [hq, dite_false]; exact Nat.coprime_one_left q
  · simp only [hq, dite_true]; exact (hmax q hq).choose_spec.2
end MathlibExt.NumberTheory.MaynardSieve
