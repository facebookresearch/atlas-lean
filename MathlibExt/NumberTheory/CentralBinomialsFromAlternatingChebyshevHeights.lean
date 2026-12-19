/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # A factorial product of least common multiples -/

namespace MetaMathlibExt
open Finset
private def J (n : ℕ) :=
  Icc 1 n

private theorem swap (p n : ℕ) (pp : p.Prime) :
    (∑ j ∈ J n, p.log (n / j)) = ∑ e ∈ J n, n / (p ^ e) := by
  let V (j e : ℕ) := if p ^ e * j ≤ n then 1 else 0
  have row (j : ℕ) (hj : j ∈ J n) : p.log (n / j) = ∑ e ∈ J n, V j e := by
    obtain ⟨lo, hi⟩ := mem_Icc.mp hj; have q : 0 < n / j := Nat.div_pos hi lo
    have u := (Nat.log_le_self p (n / j)).trans (Nat.div_le_self _ _)
    have eq : (J n).filter (fun e ↦ p ^ e * j ≤ n) = Icc 1 (p.log (n / j)) := by
      ext e
      simp only [J, mem_filter, mem_Icc, ← Nat.le_div_iff_mul_le lo,
        ← Nat.le_log_iff_pow_le pp.one_lt q.ne'];
      omega
    unfold V; rw [← sum_filter, eq, sum_const, Nat.card_Icc]; simp
  have col (e : ℕ) : (∑ j ∈ J n, V j e) = n / p ^ e := by
    have eq : (J n).filter (fun j ↦ p ^ e * j ≤ n) = Icc 1 (n / p ^ e) := by
      ext j
      simp only [J, mem_filter, mem_Icc, mul_comm (p ^ e) j,
        ← Nat.le_div_iff_mul_le (pow_pos pp.pos _)];
      have := Nat.div_le_self n (p ^ e); omega
    unfold V; rw [← sum_filter, eq, sum_const, Nat.card_Icc]; simp
  calc
    _ = ∑ j ∈ J n, ∑ e ∈ J n, V j e := sum_congr rfl row
    _ = ∑ e ∈ J n, ∑ j ∈ J n, V j e := sum_comm
    _ = _ := sum_congr rfl fun e _ ↦ col e

private theorem fact (n : ℕ) : (∏ j ∈ J n, (n / j).lcmUpto) = n.factorial := by
  have nz : (∏ j ∈ J n, (n / j).lcmUpto) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun _ _ ↦ Nat.lcmUpto_ne_zero _)
  apply Nat.eq_of_factorization_eq nz (Nat.factorial_ne_zero n); intro p;
  by_cases pp : p.Prime
  · rw [Nat.factorization_prod (fun _ _ ↦ Nat.lcmUpto_ne_zero _), Finsupp.finsetSum_apply];
    simp only [Nat.factorization_lcmUpto _ pp];
    rw [swap _ _ pp,
      Nat.factorization_factorial pp (Nat.lt_succ_of_le (Nat.log_le_self p n))];
    rfl
  · simp [Nat.factorization_eq_zero_of_not_prime _ pp]

private def E (n : ℕ) :=
  ∏ j ∈ (J (2 * n)).filter Even, (2 * n / j).lcmUpto

private def O (n : ℕ) :=
  ∏ j ∈ (J (2 * n)).filter (fun j ↦ ¬Even j), (2 * n / j).lcmUpto

private theorem evens (n : ℕ) : E n = n.factorial := by
  rw [← fact]; symm; unfold E;
  refine prod_bij' (fun j _ ↦ 2 * j) (fun j _ ↦ j / 2) ?_ ?_ ?_ ?_ ?_
  · intro j hj; obtain ⟨a, b⟩ := mem_Icc.mp hj;
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, ⟨j, by omega⟩⟩
  · intro j hj;
    obtain ⟨⟨a, b⟩, ⟨t, ht⟩⟩ :=
      show (1 ≤ j ∧ j ≤ 2 * n) ∧ Even j from (and_congr_left' mem_Icc).mp (mem_filter.mp hj);
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  · intro j _; omega
  · intro j hj; obtain ⟨t, h⟩ := (mem_filter.mp hj).2; omega
  · intro j _; rw [Nat.mul_div_mul_left n j (by decide : 0 < 2)]

private theorem binom (n : ℕ) : (2 * n).choose n * E n = O n := by
  have h : (2 * n).factorial = E n * O n :=
    (fact _).symm.trans
      (prod_filter_mul_prod_filter_not (J (2 * n)) Even (fun j ↦ (2 * n / j).lcmUpto)).symm
  have g := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega);
  rw [show 2 * n - n = n by omega, h, evens] at g; rw [evens];
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n) (g.trans (mul_comm _ _))

private theorem logs (n : ℕ) :
    Real.log ((2 * n).choose n) +
        ∑ j ∈ (J (2 * n)).filter Even, Chebyshev.psi (2 * n / j : ℕ) =
      ∑ j ∈ (J (2 * n)).filter (fun j ↦ ¬Even j), Chebyshev.psi (2 * n / j : ℕ) := by
  have pos (m j : ℕ) : ((m / j).lcmUpto : ℝ) ≠ 0 := by exact_mod_cast Nat.lcmUpto_ne_zero _
  have logE :
    Real.log (E n : ℝ) = ∑ j ∈ (J (2 * n)).filter Even, Chebyshev.psi (2 * n / j : ℕ) := by
    simp only [E, Nat.cast_prod, Chebyshev.psi_eq_log_lcmUpto];
    exact Real.log_prod (fun j _ ↦ pos _ j)
  have logO :
    Real.log (O n : ℝ) =
      ∑ j ∈ (J (2 * n)).filter (fun j ↦ ¬Even j), Chebyshev.psi (2 * n / j : ℕ) := by
    simp only [O, Nat.cast_prod, Chebyshev.psi_eq_log_lcmUpto]
    exact Real.log_prod (fun j _ ↦ pos _ j)
  rw [← logE, ← logO, ←
    Real.log_mul (by exact_mod_cast Nat.choose_ne_zero (show n ≤ 2 * n by omega))
      (by rw [evens]; exact_mod_cast Nat.factorial_ne_zero n),
    ← Nat.cast_mul, binom]

private def ends : Fin 9 → ℕ :=
  ![9, 16, 25, 32, 49, 64, 100, 125, 128]

private def number : Fin 9 → ℕ :=
  ![4, 6, 9, 11, 15, 18, 25, 30, 31]

private def base : Fin 9 → ℕ :=
  ![210, 30030, 223092870, 200560490130, 614889782588491410, 117288381359406970983270,
    2305567963945518424753102147331756070, 31610054640417607788145206291543662493274686990,
    4014476939333036189094441199026045136645885247730]

private def extra : Fin 9 → ℕ :=
  ![12, 24, 120, 720, 5040, 10080, 30240, 1663200, 3326400]

private theorem num (i : Fin 9) :
    let x := ends i;
    x.primeCounting = number i ∧ primorial x = base i ∧ x.lcmUpto = base i * extra i := by
  dsimp only; rw [← Nat.primesLE_card_eq_primeCounting]
  exact
    (by decide +kernel :
        ∀ i : Fin 9,
          (ends i).primesLE.card = number i ∧
            primorial (ends i) = base i ∧ (ends i).lcmUpto = base i * extra i)
      i

/-- **Central binomial coefficients from alternating Chebyshev heights**

Let $L(x)=\mathrm{lcm}(1,\ldots,x)$, $T(x)=\prod_{p\le x}p$, with empty products one.
Then $n!=\prod_{j=1}^n L(\lfloor n/j\rfloor)$. Splitting the product for $(2n)!$ into even
and odd $j$ gives $\binom{2n}{n}\prod_{j\text{ even}} L(\lfloor2n/j\rfloor)$ equal to
the corresponding odd product, for $1\le j\le2n$. Taking logs uses the unshifted
$\psi(x)=\log L(x)$, not the manuscript’s extra initial riser $\log(2\pi)$; also
$\theta(x)=\log T(x)$. The central binomial values at $n=8,16,32,64$ are
$12870,601080390,1832624140942590534,23951146041928082866135587776380551750$.
At $x=9$, the prime count and the pair $T(x),L(x)/T(x)$ are
$4,\ 210,\ 12$.
At $x=16$, the prime count and the pair $T(x),L(x)/T(x)$ are
$6,\ 30030,\ 24$.
At $x=25$, the prime count and the pair $T(x),L(x)/T(x)$ are
$9,\ 223092870,\ 120$.
At $x=32$, the prime count and the pair $T(x),L(x)/T(x)$ are
$11,\ 200560490130,\ 720$.
At $x=49$, the prime count and the pair $T(x),L(x)/T(x)$ are
$15,\ 614889782588491410,\ 5040$.
At $x=64$, the prime count and the pair $T(x),L(x)/T(x)$ are
$18,\ 117288381359406970983270,\ 10080$.
At $x=100$, the prime count and the pair $T(x),L(x)/T(x)$ are
$25,\ 2305567963945518424753102147331756070,\ 30240$.
At $x=125$, the prime count and the pair $T(x),L(x)/T(x)$ are
$30,\ 31610054640417607788145206291543662493274686990,\ 1663200$.
At $x=128$, the prime count and the pair $T(x),L(x)/T(x)$ are
$31,\ 4014476939333036189094441199026045136645885247730,\ 3326400$.

Source: Barry Mazur and William Stein, [Prime Numbers and the Riemann Hypothesis](https://github.com/williamstein/rh/blob/6f31aafa5bfb3f52ba1ae4b39c4ba409bdc01a34/rh/rh.tex#L2147-L2181),
“Tinkering with the carpentry of the staircase of primes”. The factorial and binomial
products are finite deductions. -/
public theorem central_binomials_from_alternating_chebyshev_heights :
    let D (n : ℕ) := Icc 1 n
    (∀ n : ℕ, (∏ j ∈ D n, (n / j).lcmUpto) = n.factorial) ∧
      (∀ n : ℕ,
          (2 * n).choose n * (∏ j ∈ (D (2 * n)).filter Even, (2 * n / j).lcmUpto) =
            ∏ j ∈ (D (2 * n)).filter (fun j ↦ ¬Even j), (2 * n / j).lcmUpto) ∧
        (∀ n : ℕ,
            Real.log ((2 * n).choose n) +
                ∑ j ∈ (D (2 * n)).filter Even, Chebyshev.psi (2 * n / j : ℕ) =
              ∑ j ∈ (D (2 * n)).filter (fun j ↦ ¬Even j), Chebyshev.psi (2 * n / j : ℕ)) ∧
          [8, 16, 32, 64].map (fun n : ℕ ↦ (2 * n).choose n) =
              [12870, 601080390, 1832624140942590534,
                23951146041928082866135587776380551750] ∧
            ∀ i : Fin 9,
              let x : ℕ := ![9, 16, 25, 32, 49, 64, 100, 125, 128] i;
              let t : ℕ :=
                ![210, 30030, 223092870, 200560490130, 614889782588491410,
                    117288381359406970983270, 2305567963945518424753102147331756070,
                    31610054640417607788145206291543662493274686990,
                    4014476939333036189094441199026045136645885247730]
                  i;
              let q : ℕ := ![12, 24, 120, 720, 5040, 10080, 30240, 1663200, 3326400] i
              x.primeCounting = ![4, 6, 9, 11, 15, 18, 25, 30, 31] i ∧
                Chebyshev.theta x = Real.log t ∧
                  Chebyshev.psi x = Real.log ((t * q : ℕ) : ℝ) := by
  intro d; refine ⟨fact, binom, logs, ?_, ?_⟩
  · decide +kernel
  · intro i;
    change
      (ends i).primeCounting = number i ∧
        Chebyshev.theta (ends i) = Real.log (base i) ∧
          Chebyshev.psi (ends i) = Real.log (((base i) * (extra i) : ℕ) : ℝ);
    obtain ⟨c, t, l⟩ := num i;
    exact
      ⟨c, by
        simpa only [Chebyshev.theta_eq_log_primorial, Nat.floor_natCast] using
          congrArg (fun n : ℕ ↦ Real.log (n : ℝ)) t,
        (Chebyshev.psi_eq_log_lcmUpto _).trans (congrArg (fun n : ℕ ↦ Real.log (n : ℝ)) l)⟩

end MetaMathlibExt
