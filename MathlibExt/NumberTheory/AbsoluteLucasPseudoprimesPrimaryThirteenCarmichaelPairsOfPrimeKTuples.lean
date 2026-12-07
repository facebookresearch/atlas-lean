/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesInfinitePrimaryFiveCarmichaelOfPrimeKTuples
import Mathlib.Tactic.NormNum.LegendreSymbol
import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesIsSignatureCarmichaelIff

/-!
# Primary and secondary thirteen-Carmichael numbers

This module defines `IsSecondaryDCarmichael` and proves that the prime k-tuples hypothesis
gives the stated primary and secondary thirteen-Carmichael constructions and infinitely many
simultaneous prime parameters.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 9 (`integers-2026-A102-thm-9`).
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Secondary $D$-Carmichael number.** Let $D$ be an integer. A natural number $n$ is a
secondary $D$-Carmichael number when $n$ is a $D$-Carmichael number,
$|s_p(n) - \varepsilon_n| \le 2 (p - \varepsilon_p)$ for every prime $p \mid n$, and
$|s_p(n) - \varepsilon_n| > p - \varepsilon_p$ for some prime $p \mid n$, where
$\varepsilon_m = \left(\frac{D}{m}\right)$ is the Jacobi symbol and $s_p(n) = \sum_i c_i
\varepsilon_p^i$ is the extended digit sum of the base-$p$ expansion $n = \sum_i c_i p^i$.

In the paper's terms, $n$ has degree exactly two: the number $d_p$ with
$s_p(n) = \varepsilon_n + d_p (p - \varepsilon_p)$ satisfies $|d_p| \le 2$ for every prime
$p \mid n$ and $|d_p| > 1$ for some.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Definition 3. -/
def IsSecondaryDCarmichael (D : ℤ) (n : ℕ) : Prop :=
  IsDCarmichael D n ∧
    (∀ p ∈ n.primeFactors, |lucasDigitSum D p n - jacobiSym D n| ≤ 2 * (p - jacobiSym D p)) ∧
    ∃ p ∈ n.primeFactors, p - jacobiSym D p < |lucasDigitSum D p n - jacobiSym D n|

private def factor (j : Fin 4) (x : ℕ) : ℕ :=
  match j.val with
  | 0 => 78 * x + 137
  | 1 => 78 * x + 139
  | 2 => 468 * x + 827
  | _ => 468 * x + 829

private def indices (i : Fin 3) : List (Fin 4) :=
  match i.val with
  | 0 => [0, 1, 2]
  | 1 => [0, 1, 3]
  | _ => [0, 1, 2, 3]

private def factors (i : Fin 3) (x : ℕ) : List ℕ :=
  (indices i).map (fun j => factor j x)

private def number (i : Fin 3) (x : ℕ) : ℕ :=
  match i.val with
  | 0 => factor 0 x * factor 1 x * factor 2 x
  | 1 => factor 0 x * factor 1 x * factor 3 x
  | _ => factor 0 x * factor 1 x * factor 2 x * factor 3 x

private def sign (j : Fin 4) : ℤ :=
  if j = 0 ∨ j = 2 then -1 else 1

private def signature (i : Fin 3) : List ℤ :=
  (indices i).map sign

private def digitList (i : Fin 3) (j : Fin 4) (x : ℕ) : List ℕ :=
  match i.val, j.val with
  | 0, 0 => [0, 10, 17, 6]
  | 0, 1 => [0, 14, 78 * x + 120, 5]
  | 0, _ => [0, 13 * x + 22, 13 * x + 23]
  | 1, 0 => [0, 14, 19, 6]
  | 1, 1 => [0, 10, 78 * x + 122, 5]
  | 1, _ => [0, 455 * x + 805, 13 * x + 22]
  | _, 0 => if x = 0 then [0, 70, 42, 8, 37] else [0, 70, 179, 144, 36]
  | _, 1 => match x with
    | 0 => [0, 69, 39, 135, 34]
    | t + 1 => [0, 78 * t + 147, 178, 78 * t + 73, 35]
  | _, 2 => [0, 26 * x + 44, 39 * x + 68, 13 * x + 23]
  | _, _ => [0, 26 * x + 48, 429 * x + 759, 13 * x + 22]

private lemma number_eq_prod (i : Fin 3) (x : ℕ) : number i x = (factors i x).prod := by
  fin_cases i <;> simp [number, factors, indices, mul_assoc]

private lemma factor_bounds (j : Fin 4) (x : ℕ) : 13 < factor j x := by
  fin_cases j <;> simp [factor]

private lemma factor_odd (j : Fin 4) (x : ℕ) : Odd (factor j x) := by
  rw [Nat.odd_iff]
  fin_cases j <;> norm_num [factor, Nat.add_mod, Nat.mul_mod]

private lemma factor_jacobi (j : Fin 4) (x : ℕ) : jacobiSym 13 (factor j x) = sign j := by
  change jacobiSym ((13 : ℕ) : ℤ) (factor j x) = sign j
  rw [jacobiSym.quadratic_reciprocity_one_mod_four (by decide) (factor_odd j x),
    jacobiSym.mod_left]
  fin_cases j <;> norm_num [factor, sign, Int.add_emod, Int.mul_emod]

private lemma number_jacobi (i : Fin 3) (x : ℕ) :
    jacobiSym 13 (number i x) = (signature i).prod := by
  rw [number_eq_prod, jacobiSym.list_prod_right]
  · simp [factors, signature, List.map_map, Function.comp_def, factor_jacobi]
  · intro p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    have := factor_bounds j x
    omega

private lemma digits_identity (i : Fin 3) (j : Fin 4) (x : ℕ) (hj : j ∈ indices i) :
    Nat.ofDigits (factor j x) (digitList i j x) = number i x := by
  fin_cases i <;> fin_cases j <;>
    simp only [indices, List.mem_cons, List.not_mem_nil, or_false, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, or_true] at hj
  · change Nat.ofDigits (78 * x + 137) [0, 10, 17, 6] =
      (78 * x + 137) * (78 * x + 139) * (468 * x + 827)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (78 * x + 139) [0, 14, 78 * x + 120, 5] =
      (78 * x + 137) * (78 * x + 139) * (468 * x + 827)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (468 * x + 827) [0, 13 * x + 22, 13 * x + 23] =
      (78 * x + 137) * (78 * x + 139) * (468 * x + 827)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (78 * x + 137) [0, 14, 19, 6] =
      (78 * x + 137) * (78 * x + 139) * (468 * x + 829)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (78 * x + 139) [0, 10, 78 * x + 122, 5] =
      (78 * x + 137) * (78 * x + 139) * (468 * x + 829)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (468 * x + 829) [0, 455 * x + 805, 13 * x + 22] =
      (78 * x + 137) * (78 * x + 139) * (468 * x + 829)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (78 * x + 137)
      (if x = 0 then [0, 70, 42, 8, 37] else [0, 70, 179, 144, 36]) =
      (78 * x + 137) * (78 * x + 139) * (468 * x + 827) * (468 * x + 829)
    cases x with
    | zero => norm_num [Nat.ofDigits]
    | succ t =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      simp only [Nat.ofDigits, Nat.cast_id]
      ring
  · change Nat.ofDigits (78 * x + 139)
      (match x with
      | 0 => [0, 69, 39, 135, 34]
      | t + 1 => [0, 78 * t + 147, 178, 78 * t + 73, 35]) =
      (78 * x + 137) * (78 * x + 139) * (468 * x + 827) * (468 * x + 829)
    cases x with
    | zero => norm_num [Nat.ofDigits]
    | succ t =>
      simp only [Nat.ofDigits, Nat.cast_id]
      ring
  · change Nat.ofDigits (468 * x + 827) [0, 26 * x + 44, 39 * x + 68, 13 * x + 23] =
      (78 * x + 137) * (78 * x + 139) * (468 * x + 827) * (468 * x + 829)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (468 * x + 829) [0, 26 * x + 48, 429 * x + 759, 13 * x + 22] =
      (78 * x + 137) * (78 * x + 139) * (468 * x + 827) * (468 * x + 829)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring

private lemma digits_bounds (i : Fin 3) (j : Fin 4) (x : ℕ) (hj : j ∈ indices i) :
    (∀ d ∈ digitList i j x, d < factor j x) ∧
      (∀ h : digitList i j x ≠ [], (digitList i j x).getLast h ≠ 0) := by
  fin_cases i <;> fin_cases j <;> simp [indices] at hj
  all_goals cases x <;> simp [digitList, factor, List.getLast_cons]
  all_goals omega

private lemma number_digits (i : Fin 3) (j : Fin 4) (x : ℕ) (hj : j ∈ indices i) :
    Nat.digits (factor j x) (number i x) = digitList i j x := by
  rw [← digits_identity i j x hj]
  exact Nat.digits_ofDigits _ (by have := factor_bounds j x; omega) _
    (digits_bounds i j x hj).1 (digits_bounds i j x hj).2

private lemma primary_bound (i : Fin 3) (hi : i < 2) (j : Fin 4) (x : ℕ)
    (hj : j ∈ indices i) :
    |lucasDigitSum 13 (factor j x) (number i x) - jacobiSym 13 (number i x)| ≤
      (factor j x : ℤ) - jacobiSym 13 (factor j x) := by
  rw [lucasDigitSum, number_digits i j x hj, factor_jacobi, number_jacobi]
  fin_cases i <;> fin_cases j <;> simp [indices] at hj <;> simp at hi
  all_goals norm_num [digitList, signature, indices, sign, factor, List.mapIdx_cons,
    List.mapIdx_nil]
  all_goals first | omega | (rw [abs_lt]; omega)

private lemma secondary_bound (j : Fin 4) (x : ℕ) :
    |lucasDigitSum 13 (factor j x) (number 2 x) - jacobiSym 13 (number 2 x)| ≤
      2 * ((factor j x : ℤ) - jacobiSym 13 (factor j x)) := by
  rw [lucasDigitSum, number_digits 2 j x (by fin_cases j <;> simp [indices]),
    factor_jacobi, number_jacobi]
  fin_cases j <;> cases x <;>
    norm_num [digitList, signature, indices, sign, factor, List.mapIdx_cons,
      List.mapIdx_nil]
  all_goals first | omega | (rw [abs_le]; omega)

private lemma secondary_witness (x : ℕ) :
    (factor 1 x : ℤ) - jacobiSym 13 (factor 1 x) <
      |lucasDigitSum 13 (factor 1 x) (number 2 x) - jacobiSym 13 (number 2 x)| := by
  rw [lucasDigitSum, number_digits 2 1 x (by simp [indices]), factor_jacobi, number_jacobi]
  cases x <;> norm_num [digitList, signature, indices, sign, factor, List.mapIdx_cons,
    List.mapIdx_nil]
  rw [abs_of_nonneg (by omega)]
  omega

private def localQuotient (i : Fin 3) (j : Fin 4) (x : ℕ) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 36504 * (x : ℤ) ^ 2 + 129090 * (x : ℤ) + 114120
  | 0, 1 => 36504 * (x : ℤ) ^ 2 + 129090 * (x : ℤ) + 114120
  | 0, 2 => 6084 * (x : ℤ) ^ 2 + 21515 * (x : ℤ) + 19020
  | 1, 0 => 36504 * (x : ℤ) ^ 2 + 129246 * (x : ℤ) + 114396
  | 1, 1 => 36504 * (x : ℤ) ^ 2 + 129246 * (x : ℤ) + 114396
  | 1, 3 => 6084 * (x : ℤ) ^ 2 + 21541 * (x : ℤ) + 19066
  | 2, 0 => 17083872 * (x : ℤ) ^ 3 + 90675936 * (x : ℤ) ^ 2 + 160423770 * (x : ℤ) + 94605486
  | 2, 1 => 17083872 * (x : ℤ) ^ 3 + 90675936 * (x : ℤ) ^ 2 + 160423770 * (x : ℤ) + 94605486
  | 2, 2 => 2847312 * (x : ℤ) ^ 3 + 15112656 * (x : ℤ) ^ 2 + 26737295 * (x : ℤ) + 15767581
  | 2, 3 => 2847312 * (x : ℤ) ^ 3 + 15112656 * (x : ℤ) ^ 2 + 26737295 * (x : ℤ) + 15767581
  | _, _ => 0

private lemma local_dvd (i : Fin 3) (j : Fin 4) (x : ℕ) (hj : j ∈ indices i) :
    (factor j x : ℤ) - sign j ∣ (number i x : ℤ) - (signature i).prod := by
  refine ⟨localQuotient i j x, ?_⟩
  fin_cases i <;> fin_cases j <;> simp [indices] at hj
  all_goals simp only [number, indices, signature, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  all_goals dsimp [factor, sign, localQuotient]
  all_goals (push_cast; ring)

private lemma factors_strict (i : Fin 3) (x : ℕ) :
    (factors i x).Pairwise (· < ·) := by
  fin_cases i <;> simp [factors, indices, List.pairwise_cons, factor] <;> omega

private lemma number_pos (i : Fin 3) (x : ℕ) : 0 < number i x := by
  fin_cases i <;> simp [number, factor]

private lemma number_odd (i : Fin 3) (x : ℕ) : Odd (number i x) := by
  fin_cases i
  · exact ((factor_odd 0 x).mul (factor_odd 1 x)).mul (factor_odd 2 x)
  · exact ((factor_odd 0 x).mul (factor_odd 1 x)).mul (factor_odd 3 x)
  · exact (((factor_odd 0 x).mul (factor_odd 1 x)).mul (factor_odd 2 x)).mul
      (factor_odd 3 x)

private lemma primeFactorsList_eq (i : Fin 3) (x : ℕ)
    (hp : ∀ j : Fin 4, (factor j x).Prime) :
    (number i x).primeFactorsList = factors i x := by
  have hperm := Nat.primeFactorsList_unique (n := number i x) (l := factors i x)
    (number_eq_prod i x).symm (by
      intro p hmem
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmem
      exact hp j)
  exact (List.Perm.eq_of_pairwise' ((factors_strict i x).imp (fun h => h.le))
    (Nat.primeFactorsList_sorted _).pairwise hperm).symm

private lemma family_carmichael (i : Fin 3) (x : ℕ)
    (hp : ∀ j : Fin 4, (factor j x).Prime) : IsDCarmichael 13 (number i x) := by
  have hfac := primeFactorsList_eq i x hp
  have hsign : ∀ e ∈ signature i, e = 1 ∨ e = -1 := by
    fin_cases i <;> norm_num [signature, indices, sign]
  have hlen : 2 ≤ (signature i).length := by fin_cases i <;> decide
  have hsf : Squarefree (number i x) :=
    (Nat.squarefree_iff_nodup_primeFactorsList (number_pos i x).ne').mpr
      (hfac ▸ (factors_strict i x).nodup)
  have hsig : IsSignatureCarmichael (signature i) (number i x) := by
    apply (isSignatureCarmichael_iff hsign hlen (number_odd i x)).mpr
    refine ⟨hsf, ?_, ?_⟩
    · rw [hfac]
      simp [factors, signature]
    · intro pe hpe
      rw [hfac] at hpe
      fin_cases i <;> simp only [factors, signature, indices, List.map_cons, List.map_nil,
        List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false] at hpe
      · rcases hpe with rfl | rfl | rfl
        · exact local_dvd 0 0 x (by simp [indices])
        · exact local_dvd 0 1 x (by simp [indices])
        · exact local_dvd 0 2 x (by simp [indices])
      · rcases hpe with rfl | rfl | rfl
        · exact local_dvd 1 0 x (by simp [indices])
        · exact local_dvd 1 1 x (by simp [indices])
        · exact local_dvd 1 3 x (by simp [indices])
      · rcases hpe with rfl | rfl | rfl | rfl
        · exact local_dvd 2 0 x (by simp [indices])
        · exact local_dvd 2 1 x (by simp [indices])
        · exact local_dvd 2 2 x (by simp [indices])
        · exact local_dvd 2 3 x (by simp [indices])
  apply hsig.2.2.2.2.2 13 (by norm_num)
  rw [hfac]
  simp [factors, signature, List.map_map, Function.comp_def, factor_jacobi]

private lemma family_primary (i : Fin 3) (hi : i < 2) (x : ℕ)
    (hp : ∀ j : Fin 4, (factor j x).Prime) :
    IsPrimaryDCarmichael 13 (number i x) ∧
      (number i x).primeFactorsList.map (fun p => jacobiSym 13 p) = signature i := by
  have hfac := primeFactorsList_eq i x hp
  refine ⟨⟨family_carmichael i x hp, ?_⟩, ?_⟩
  · intro p hmem
    rw [Nat.mem_primeFactors_iff_mem_primeFactorsList, hfac] at hmem
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hmem
    exact primary_bound i hi j x hj
  · rw [hfac]
    simp [factors, signature, List.map_map, Function.comp_def, factor_jacobi]

private lemma family_secondary (x : ℕ) (hp : ∀ j : Fin 4, (factor j x).Prime) :
    IsSecondaryDCarmichael 13 (number 2 x) := by
  have hfac := primeFactorsList_eq 2 x hp
  refine ⟨family_carmichael 2 x hp, ?_, factor 1 x, ?_, secondary_witness x⟩
  · intro p hmem
    rw [Nat.mem_primeFactors_iff_mem_primeFactorsList, hfac] at hmem
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmem
    exact secondary_bound j x
  · rw [Nat.mem_primeFactors_iff_mem_primeFactorsList, hfac]
    simp [factors, indices]

/-- **Primary and secondary $13$-Carmichael numbers from prime quadruples.** Assume the prime
$k$-tuples conjecture (the paper's Conjecture 1) in the following form: for every finite list
of linear forms $a_i x + b_i$ with integers $a_i \ge 1$ and $b_i$ such that for every prime
$\ell$ there is an integer $x$ with $\ell \nmid \prod_i (a_i x + b_i)$, there are infinitely
many natural numbers $x$ at which every $a_i x + b_i$ is a positive prime.
For a natural number $x$ put $p = 78x + 137$, $q = 78x + 139$, $r = 468x + 827$ and
$s = 468x + 829$. Then, first, for every natural number $x$ with $p$, $q$, $r$ and $s$ all
prime: $pqr$ and $pqs$ are primary $13$-Carmichael numbers; the Jacobi symbols
$(13 \mid \cdot)$ at the prime factors of $pqr$, listed in increasing order, are $-1, 1, -1$,
and those at the prime factors of $pqs$ are $-1, 1, 1$; and $pqrs$ is a secondary
$13$-Carmichael number. Second, there are infinitely many natural numbers $x$ with $p$, $q$,
$r$ and $s$ all prime.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 9 (`integers-2026-A102-thm-9`). -/
public theorem primaryThirteenCarmichael_pairs_of_primeKTuples
    (hk : ∀ l : List (ℤ × ℤ), (∀ ab ∈ l, 1 ≤ ab.1) →
      (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * x + ab.2).prod) →
      {x : ℕ | ∀ ab ∈ l,
        0 < ab.1 * (x : ℤ) + ab.2 ∧ (ab.1 * (x : ℤ) + ab.2).natAbs.Prime}.Infinite) :
    (∀ x : ℕ, (78 * x + 137).Prime → (78 * x + 139).Prime → (468 * x + 827).Prime →
      (468 * x + 829).Prime →
      IsPrimaryDCarmichael 13 ((78 * x + 137) * (78 * x + 139) * (468 * x + 827)) ∧
      IsPrimaryDCarmichael 13 ((78 * x + 137) * (78 * x + 139) * (468 * x + 829)) ∧
      (((78 * x + 137) * (78 * x + 139) * (468 * x + 827)).primeFactorsList.map
        fun p => jacobiSym 13 p) = [-1, 1, -1] ∧
      (((78 * x + 137) * (78 * x + 139) * (468 * x + 829)).primeFactorsList.map
        fun p => jacobiSym 13 p) = [-1, 1, 1] ∧
      IsSecondaryDCarmichael 13
        ((78 * x + 137) * (78 * x + 139) * (468 * x + 827) * (468 * x + 829))) ∧
    {x : ℕ | (78 * x + 137).Prime ∧ (78 * x + 139).Prime ∧ (468 * x + 827).Prime ∧
      (468 * x + 829).Prime}.Infinite
    := by
  constructor
  · intro x hp hq hr hs
    have hprime : ∀ j : Fin 4, (factor j x).Prime := by
      intro j
      fin_cases j
      · exact hp
      · exact hq
      · exact hr
      · exact hs
    have h₀ := family_primary 0 (by decide) x hprime
    have h₁ := family_primary 1 (by decide) x hprime
    simpa [number, indices, signature, sign, factor, mul_assoc] using
      And.intro h₀.1 (And.intro h₁.1
        (And.intro h₀.2 (And.intro h₁.2 (family_secondary x hprime))))
  · let l : List (ℤ × ℤ) := [(78, 137), (78, 139), (468, 827), (468, 829)]
    have hpos : ∀ ab ∈ l, 1 ≤ ab.1 := by norm_num [l]
    have hadm : ∀ ℓ : ℕ, ℓ.Prime →
        ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * x + ab.2).prod := by
      intro ℓ hℓ
      by_contra! h
      have hd (x : ℕ) : ℓ ∣ number 2 x := by
        have hx := h (x : ℤ)
        have heval : (l.map fun ab => ab.1 * (x : ℤ) + ab.2).prod =
            (number 2 x : ℤ) := by
          simp [l, number, factor, Nat.cast_mul, Nat.cast_add, mul_assoc]
        rw [heval] at hx
        exact_mod_cast hx
      have hg := Nat.dvd_gcd (hd 0) (hd 1)
      have he : Nat.gcd (number 2 0) (number 2 1) = 1 := by
        norm_num [number, factor]
      rw [he] at hg
      exact hℓ.ne_one (Nat.dvd_one.mp hg)
    apply (hk l hpos hadm).mono
    intro x hx
    have h₀ := (hx (78, 137) (by simp [l])).2
    have h₁ := (hx (78, 139) (by simp [l])).2
    have h₂ := (hx (468, 827) (by simp [l])).2
    have h₃ := (hx (468, 829) (by simp [l])).2
    exact ⟨by exact_mod_cast h₀, by exact_mod_cast h₁,
      by exact_mod_cast h₂, by exact_mod_cast h₃⟩

end

end MetaMathlibExt
