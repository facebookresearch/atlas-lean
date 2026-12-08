/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Combinatorics.Enumerative.Composition
public import MathlibExt.NumberTheory.GibonacciNumber
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import MathlibExt.NumberTheory.GibonacciCassini
import MathlibExt.NumberTheory.HoradamCompositionSumRecurrence

/-!
# Translates of Gibonacci sequences as composition sums

For nonnegative integer seeds not both zero, shifted Gibonacci numbers with shift $m \ge 3$
and half-subsequences with shift $m \ge 0$ are weighted sums over ordered compositions of
$n \ge 1$. For seeds $y,z$, the relevant square roots in $\mathbb{C}$ have squares
$(-1)^m(y^2+yz-z^2)$ for the translates and $(-1)^{m+1}(y^2+yz-z^2)$ for the half-subsequences.
For the latter, the root must differ from $G_m$ if $m < 4$.

## References

* Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical Recurrent
  Sequences*, INTEGERS 25 (2025), Article A97, Theorem 1 (p. 6), Theorem 2, equation (28)
  (p. 9), and Corollary 6, equation (43) (p. 17).
  https://math.colgate.edu/~integers/z97/z97.pdf
* Dan Guyer and aBa Mbirika, *GCD of Sums of k Consecutive Fibonacci, Lucas, and Generalized
  Fibonacci Numbers*, Journal of Integer Sequences 24 (2021), Article 21.9.8,
  Proposition 7 (p. 5), for the generalized Cassini identity.
  https://cs.uwaterloo.ca/journals/JIS/VOL24/Mbirika/mb5.pdf
* Stanley Rabinowitz, *Algorithmic Manipulation of Second-Order Linear Recurrences*,
  The Fibonacci Quarterly 37 (1999), 162–177, Theorem 8 (p. 166), for the more general Cassini
  identity cited by Guyer and Mbirika.
  https://www.fq.math.ca/Scanned/37-2/rabinowitz2.pdf
* `MathlibExt.NumberTheory.HoradamCompositionSumRecurrence` supplies the public recurrence
  from Theorem 1; `MathlibExt.NumberTheory.GibonacciCassini` supplies the Cassini identity.
-/

namespace MetaMathlibExt

open scoped BigOperators

namespace gibonacci_add_eq_composition_sum

open Finset PowerSeries

private def prepend (n : ℕ) (p : Σ i : Fin (n + 1), Composition (n - i.val)) :
    Composition (n + 1) :=
  ((Composition.single (p.1.val + 1) (Nat.succ_pos _)).append p.2).cast (by
    have := p.1.isLt
    omega)

-- A nonempty composition is determined by its first part and the remaining composition.
private lemma prepend_bijective (n : ℕ) : Function.Bijective (prepend n) := by
  constructor
  · rintro ⟨i, c⟩ ⟨j, d⟩ h
    have hblocks := congrArg Composition.blocks h
    change (i.val + 1) :: c.blocks = (j.val + 1) :: d.blocks at hblocks
    obtain ⟨hij, hcd⟩ := List.cons.inj hblocks
    have : i = j := Fin.ext (by omega)
    subst j
    rw [Composition.ext hcd]
  · rintro ⟨l, hpos, hsum⟩
    obtain _ | ⟨b, l⟩ := l
    · simp at hsum
    cases b with
    | zero => simp at hpos
    | succ i =>
      simp only [List.sum_cons] at hsum
      let c : Composition (n - i) :=
        ⟨l, fun h => hpos (List.mem_cons_of_mem _ h), by omega⟩
      exact ⟨⟨⟨i, by omega⟩, c⟩, rfl⟩

private noncomputable def compositionSum (w : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ c : Composition n, (c.blocks.map w).prod

private lemma compositionSum_zero (w : ℕ → ℂ) : compositionSum w 0 = 1 := by
  simp [compositionSum, (Composition.blocks_eq_nil _).mpr rfl, composition_card]

private lemma compositionSum_succ (w : ℕ → ℂ) (n : ℕ) :
    compositionSum w (n + 1) =
      ∑ i ∈ range (n + 1), w (i + 1) * compositionSum w (n - i) := by
  let e := Equiv.ofBijective (prepend n) (prepend_bijective n)
  unfold compositionSum
  rw [← e.sum_comp, Fintype.sum_sigma, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  change (((i.val + 1) :: c.blocks).map w).prod = _
  rw [List.map_cons, List.prod_cons]

private lemma compositionSeries (w : ℕ → ℂ) :
    mk (compositionSum w) = 1 + X * (mk (fun j => w (j + 1)) * mk (compositionSum w)) := by
  ext n
  cases n with
  | zero => simp [compositionSum_zero]
  | succ n =>
    rw [map_add, coeff_succ_X_mul, coeff_mk, coeff_one, ite_eq_right (Nat.succ_ne_zero _),
      zero_add, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => coeff i (mk fun k => w (k + 1)) * coeff j (mk (compositionSum w)))]
    simpa only [coeff_mk] using compositionSum_succ w n

private def weight (a D x : ℂ) (j : ℕ) : ℂ := (D * j + a) * x ^ (j - 1)

-- Clearing the geometric denominators gives a quadratic equation for the composition series.
private lemma weightedSeries (a D x : ℂ) :
    let S := mk (compositionSum (weight a D x))
    S * (1 - C (2 * x + (a + D)) * X + C (x ^ 2 + a * x) * X ^ 2) =
      1 - C (2 * x) * X + C (x ^ 2) * X ^ 2 := by
  let S := mk (compositionSum (weight a D x))
  let W := mk (fun j => weight a D x (j + 1))
  let T : ℂ⟦X⟧ := 1 - C x * X
  change S * _ = _
  have hT : T ^ 2 = 1 - C (2 * x) * X + C (x ^ 2) * X ^ 2 := by
    rw [show 2 * x = x + x by ring, map_add, map_pow]
    dsimp [T]
    ring
  have hW : W * T ^ 2 = C (a + D) - C (a * x) * X := by
    rw [hT, mul_add, mul_sub, mul_one, ← mul_assoc, ← mul_assoc, pow_two X, ← mul_assoc]
    ext n
    rcases n with _ | _ | n
    · simp [W, weight]
      ring
    · simp [W, weight]
      ring
    · simp only [map_add (coeff _), map_sub (coeff _), coeff_mk, coeff_succ_mul_X, coeff_mul_C,
        coeff_C, Nat.succ_ne_zero, ite_false, W, weight, Nat.add_sub_cancel, Nat.cast_add,
        Nat.cast_one, sub_zero, pow_succ]
      ring
  have hS : S - X * (W * S) = 1 := sub_eq_iff_eq_add.mpr (compositionSeries _)
  have hden : (1 - C (2 * x + (a + D)) * X + C (x ^ 2 + a * x) * X ^ 2 : ℂ⟦X⟧) =
      T ^ 2 - X * (C (a + D) - C (a * x) * X) := by
    simp only [hT, map_add]
    ring
  calc
    S * _ = (S - X * (W * S)) * T ^ 2 := by rw [hden, ← hW]; ring
    _ = _ := by rw [hS, one_mul, hT]

private lemma weightedSum_initial (a D x : ℂ) :
    let S := compositionSum (weight a D x)
    S 1 = a + D ∧ S 2 = (a + D) ^ 2 + (a + 2 * D) * x := by
  let S := compositionSum (weight a D x)
  have h := weightedSeries a D x
  change mk S * _ = _ at h
  rw [mul_add, mul_sub, mul_one, ← mul_assoc, ← mul_assoc] at h
  have hs1 : S 1 = a + D := by
    change compositionSum (weight a D x) (0 + 1) = _
    rw [compositionSum_succ]
    simp [weight, compositionSum_zero, add_comm]
  refine ⟨hs1, ?_⟩
  have h2 := congrArg (coeff 2) h
  simp (disch := omega) only [map_add (coeff _), map_sub (coeff _), coeff_mk,
    coeff_succ_mul_X, coeff_mul_C, coeff_mul_X_pow', coeff_one, coeff_C, hs1,
    show S 0 = 1 from compositionSum_zero _, Nat.sub_self, ite_true] at h2
  norm_num at h2
  linear_combination h2

private lemma weight_prod (a D x : ℂ) {n : ℕ} (c : Composition n) :
    (c.blocks.map (weight a D x)).prod =
      x ^ (n - c.length) * ∏ i : Fin c.length, (D * (c.blocksFun i : ℂ) + a) := by
  have hsum : ∑ i : Fin c.length, (c.blocksFun i - 1) = n - c.length := by
    rw [Finset.sum_tsub_distrib _ (fun i _ => c.one_le_blocksFun i), c.sum_blocksFun]
    simp
  rw [← c.ofFn_blocksFun, List.map_ofFn, List.prod_ofFn]
  simp only [Function.comp_apply, weight, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, hsum, mul_comm]

private lemma cast_gibonacci_add_two (y z : ℤ) (k : ℕ) :
    (gibonacciNumber y z (k + 2) : ℂ) =
      (gibonacciNumber y z (k + 1) : ℂ) + gibonacciNumber y z k := by
  rw [gibonacciNumber, Int.cast_add]

private lemma gibonacci_pos_add_two (y z : ℤ) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyz : y ≠ 0 ∨ z ≠ 0) (k : ℕ) : 0 < gibonacciNumber y z (k + 2) := by
  have hnonneg (k : ℕ) : 0 ≤ gibonacciNumber y z k := by
    induction k using Nat.twoStepInduction with
    | zero => exact hy
    | one => exact hz
    | more _ ih₀ ih₁ => exact add_nonneg ih₁ ih₀
  induction k with
  | zero =>
    change 0 < z + y
    omega
  | succ k ih => exact add_pos_of_pos_of_nonneg ih (hnonneg (k + 1))

private lemma gibonacci_succ_pos_and_lt (y z : ℤ) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyz : y ≠ 0 ∨ z ≠ 0) (m : ℕ) (hm : 3 ≤ m) :
    0 < gibonacciNumber y z (m + 1) ∧
      gibonacciNumber y z m < gibonacciNumber y z (m + 1) := by
  have hpos := gibonacci_pos_add_two y z hy hz hyz
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 3 := ⟨m - 3, by omega⟩
  exact ⟨hpos (k + 2), lt_add_of_pos_right _ (hpos k)⟩

-- Match the first two coefficients and the Horadam recurrence of the rescaled sequence.
private lemma scaledSum (r s a b D : ℂ) (hD : D ^ 2 = a ^ 2 + r * a * b - s * b ^ 2)
    (hs : s ≠ 0) (hb : b ≠ 0) (hB : a + D ≠ 0) (hA : r * b + 2 * (a + D) ≠ 0)
    (g : ℕ → ℂ) (hg₁ : g 1 = b) (hg₂ : g 2 = r * b + a)
    (hg : ∀ k, g (k + 2) = r * g (k + 1) + s * g k) (n : ℕ) (hn : 1 ≤ n) :
    let B := a + D
    let A := r * b + 2 * B
    compositionSum (weight a D (-B ^ 2 / A)) n =
      A / b ^ 2 * (b * B / A) ^ n * g n := by
  let B := a + D
  let A := r * b + 2 * B
  let x := -B ^ 2 / A
  let q := b * B / A
  let W := compositionSum (weight a D x)
  change W n = A / b ^ 2 * q ^ n * g n
  change A ≠ 0 at hA
  change B ≠ 0 at hB
  obtain ⟨hW₁, hW₂⟩ := weightedSum_initial a D x
  change W 1 = B at hW₁
  change W 2 = B ^ 2 + (a + 2 * D) * x at hW₂
  have hr : 2 * x + B = r * q := by
    dsimp only [x, q]
    field_simp [hA]
    dsimp only [A]
    ring
  have hs' : x ^ 2 + a * x = -(s * q ^ 2) := by
    dsimp only [x, q]
    field_simp [hA]
    dsimp only [A, B]
    linear_combination hD
  let R := r * q
  let S := s * q ^ 2
  let p := -(a * x) / S
  have hx : x ≠ 0 := div_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ hB)) hA
  have hS : S ≠ 0 := mul_ne_zero hs (pow_ne_zero _ (div_ne_zero (mul_ne_zero hb hB) hA))
  have hp : p * S = -(a * x) := div_mul_cancel₀ _ hS
  have hRB : R - B = 2 * x := by
    change r * q - B = 2 * x
    linear_combination -hr
  have hdisc : 4 * S * (p - 1) = 4 * x ^ 2 := by
    change x ^ 2 + a * x = -S at hs'
    linear_combination 4 * hp - 4 * hs'
  have he : 2 * p * S / (R - B) = -a := by
    rw [mul_assoc, hp, hRB]
    field_simp [hx]
  have hstep (k : ℕ) : W (k + 3) = R * W (k + 2) + S * W (k + 1) := by
    have h := horadam_composition_sum_recurrence p B R S
      (by rw [show B - R = - (R - B) by ring, hRB, hdisc]; ring)
      (by rw [hdisc]; exact mul_ne_zero (by norm_num) (pow_ne_zero _ hx))
      (k + 3) (by omega)
    rw [he, hRB, show 2 * x / 2 = x by ring, show B + -a = D by dsimp only [B]; ring,
      show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega] at h
    simpa only [W, compositionSum, weight_prod, sub_neg_eq_add] using h
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [hW₁, hg₁, pow_one]
    dsimp only [q]
    field_simp [hA, hb]
  | one =>
    change W 2 = A / b ^ 2 * q ^ 2 * g 2
    rw [hW₂, hg₂]
    dsimp only [x, q]
    rw [div_pow, mul_pow]
    field_simp [hA, hb]
    dsimp only [A, B]
    ring
  | more k ih₀ ih₁ =>
    rw [hstep k, ih₁, ih₀, hg (k + 1)]
    simp only [R, S, pow_succ]
    ring

private lemma scaledSum_factor (A b B : ℂ) (hA : A ≠ 0) (hb : b ≠ 0) (hB : B ≠ 0)
    (n : ℕ) (hn : 1 ≤ n) :
    A ^ (n - 1) / (b ^ ((n : ℤ) - 2) * B ^ n) * (A / b ^ 2 * (b * B / A) ^ n) =
      1 := by
  rw [zpow_sub₀ hb, zpow_natCast, zpow_ofNat, div_pow, mul_pow]
  conv in A ^ n => rw [show A ^ n = A ^ (n - 1) * A by
    rw [← pow_succ, Nat.sub_add_cancel hn]]
  field_simp [hb, hA, hB]

end gibonacci_add_eq_composition_sum

open gibonacci_add_eq_composition_sum in
/-- **Translates of a Gibonacci sequence as composition sums.** Let $y$ and $z$ be non-negative
integers, not both zero, and let $(G_k)$ be the Gibonacci sequence with $G_0 = y$ and $G_1 = z$.
Let $m \ge 3$ and $n \ge 1$, and let $D$ be a complex number with
$D^2 = (-1)^m (y^2 + yz - z^2)$. Then
$$G_{n+m} = \frac{(G_{m+2} + G_m + 2D)^{n-1}}{G_{m+1}^{n-2} (G_m + D)^n} \sum_c
\left(-\frac{(G_m + D)^2}{G_{m+2} + G_m + 2D}\right)^{n-r} \prod_{i=1}^{r} (D c_i + G_m),$$
where the sum runs over all compositions $c = (c_1, \dots, c_r)$ of $n$ (tuples of positive
integers with $c_1 + \dots + c_r = n$) and $r$ is the number of parts of $c$.

The two square roots $D$ give the two sign choices of identity (28) of the source.

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Theorem 2 (`integers-2025-A97-thm-2`). -/
public theorem gibonacci_add_eq_composition_sum (y z : ℤ) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hyz : y ≠ 0 ∨ z ≠ 0) (m : ℕ) (hm : 3 ≤ m) (D : ℂ)
    (hD : D ^ 2 = (-1) ^ m * ((y : ℂ) ^ 2 + y * z - z ^ 2)) (n : ℕ) (hn : 1 ≤ n) :
    (gibonacciNumber y z (n + m) : ℂ) =
      ((gibonacciNumber y z (m + 2) : ℂ) + gibonacciNumber y z m + 2 * D) ^ (n - 1) /
        ((gibonacciNumber y z (m + 1) : ℂ) ^ ((n : ℤ) - 2) *
          ((gibonacciNumber y z m : ℂ) + D) ^ n) *
      ∑ c : Composition n,
        (-((gibonacciNumber y z m : ℂ) + D) ^ 2 /
          ((gibonacciNumber y z (m + 2) : ℂ) + gibonacciNumber y z m + 2 * D)) ^
            (n - c.length) *
        ∏ i : Fin c.length, (D * (c.blocksFun i : ℂ) + gibonacciNumber y z m) := by
  let g (k : ℕ) := (gibonacciNumber y z (k + m) : ℂ)
  let a := (gibonacciNumber y z m : ℂ)
  let b := (gibonacciNumber y z (m + 1) : ℂ)
  let B := a + D
  let A := b + 2 * B
  let x := -B ^ 2 / A
  have hnext : (gibonacciNumber y z (m + 2) : ℂ) = b + a :=
    cast_gibonacci_add_two y z m
  have hg (k : ℕ) : g (k + 2) = g (k + 1) + g k := by
    simpa only [g, add_right_comm k] using cast_gibonacci_add_two y z (k + m)
  obtain ⟨hbpos, hablt⟩ := gibonacci_succ_pos_and_lt y z hy hz hyz m hm
  have hab : a ≠ b := by
    dsimp only [a, b]
    exact_mod_cast hablt.ne
  have hb : b ≠ 0 := by
    dsimp only [b]
    exact_mod_cast hbpos.ne'
  have hCassini : (gibonacciNumber y z (m + 2) : ℂ) * a - b ^ 2 =
      (-1 : ℂ) ^ (m + 1) * ((z : ℂ) ^ 2 - y * z - y ^ 2) := by
    have h := gibonacci_cassini_of_pos y z (m + 1) (by omega)
    rw [Nat.add_sub_cancel] at h
    dsimp only [a, b]
    exact_mod_cast h
  have hD' : D ^ 2 = a ^ 2 + a * b - b ^ 2 := by
    rw [hnext, pow_succ] at hCassini
    linear_combination hD - hCassini
  have hB : B ≠ 0 := by
    intro h
    change a + D = 0 at h
    have hDa : D = -a := by linear_combination h
    rw [hDa] at hD'
    exact mul_ne_zero hb (sub_ne_zero.mpr hab) (by linear_combination -hD')
  have hA : A ≠ 0 := by
    intro h
    change b + 2 * (a + D) = 0 at h
    have hDa : D = -(b + 2 * a) / 2 := by
      linear_combination (1 / 2 : ℂ) * h
    rw [hDa] at hD'
    exact mul_ne_zero hb hb (by linear_combination (4 / 5 : ℂ) * hD')
  have hscaled := scaledSum 1 1 a b D (by simpa only [one_mul] using hD')
    one_ne_zero hb hB (by simpa only [one_mul, A, B] using hA) g
    (by simp only [g, b, add_comm 1 m])
    (by simpa only [g, one_mul, add_comm 2 m] using hnext)
    (by simpa only [one_mul] using hg) n hn
  simp only [one_mul] at hscaled
  change compositionSum (weight a D x) n = A / b ^ 2 * (b * B / A) ^ n * g n at hscaled
  have hsum :
      (∑ c : Composition n, x ^ (n - c.length) *
        ∏ i : Fin c.length, (D * (c.blocksFun i : ℂ) + a)) =
      compositionSum (weight a D x) n :=
    Finset.sum_congr rfl fun c _ => (weight_prod a D x c).symm
  rw [hnext, show b + a + a + 2 * D = A by dsimp only [A, B]; ring]
  change g n = A ^ (n - 1) / (b ^ ((n : ℤ) - 2) * B ^ n) * _
  rw [hsum, hscaled, ← mul_assoc, scaledSum_factor A b B hA hb hB n hn, one_mul]

open gibonacci_add_eq_composition_sum in
/-- **Gibonacci subsequences $G_{2n+m}$ as composition sums.** Let $y$ and $z$ be non-negative
integers, not both zero, and let $(G_k)$ be the Gibonacci sequence with $G_0 = y$ and $G_1 = z$.
Let $m \ge 0$ and $n \ge 1$, and let $F$ be a complex number with
$F^2 = (-1)^{m+1} (y^2 + yz - z^2)$ such that $m \ge 4$ or $F \ne G_m$. Then
$$G_{2n+m} = \frac{(G_{m+3} + G_{m+1} + 2F)^{n-1}}{G_{m+2}^{n-2} (F - G_m)^n} \sum_c
\left(-\frac{(F - G_m)^2}{G_{m+3} + G_{m+1} + 2F}\right)^{n-r} \prod_{i=1}^{r} (F c_i - G_m),$$
where the sum runs over all compositions $c = (c_1, \dots, c_r)$ of $n$ (tuples of positive
integers with $c_1 + \dots + c_r = n$) and $r$ is the number of parts of $c$.

This is identity (43) of the source. For $m \le 3$ the condition $F \ne G_m$ excludes exactly
the source's cases (i) $m = 0$, $z = 2y$, (ii) $m = 1$, $y = z$, (iii) $m = 2$, $y = 0$ and
(iv) $m = 3$, $z = 0$, each with the positive root, which there equals $G_m$.

Source: Taras Goy and Mark Shattuck, *Determinantal Representations of Some Classical
Recurrent Sequences*, INTEGERS 25 (2025), Article A97, Corollary 6 (`integers-2025-A97-cor-6`). -/
public theorem gibonacci_two_mul_add_eq_composition_sum (y z : ℤ) (hy : 0 ≤ y)
    (hz : 0 ≤ z) (hyz : y ≠ 0 ∨ z ≠ 0) (m : ℕ) (F : ℂ)
    (hF : F ^ 2 = (-1) ^ (m + 1) * ((y : ℂ) ^ 2 + y * z - z ^ 2))
    (hm : 4 ≤ m ∨ F ≠ (gibonacciNumber y z m : ℂ)) (n : ℕ) (hn : 1 ≤ n) :
    (gibonacciNumber y z (2 * n + m) : ℂ) =
      ((gibonacciNumber y z (m + 3) : ℂ) + gibonacciNumber y z (m + 1) + 2 * F) ^ (n - 1) /
        ((gibonacciNumber y z (m + 2) : ℂ) ^ ((n : ℤ) - 2) *
          (-(gibonacciNumber y z m : ℂ) + F) ^ n) *
      ∑ c : Composition n,
        (-(-(gibonacciNumber y z m : ℂ) + F) ^ 2 /
          ((gibonacciNumber y z (m + 3) : ℂ) + gibonacciNumber y z (m + 1) + 2 * F)) ^
            (n - c.length) *
        ∏ i : Fin c.length, (F * (c.blocksFun i : ℂ) - gibonacciNumber y z m) := by
  let G (k : ℕ) := (gibonacciNumber y z k : ℂ)
  let g (k : ℕ) := G (2 * k + m)
  let a := -G m
  let b := G (m + 2)
  let B := a + F
  let A := 3 * b + 2 * B
  let x := -B ^ 2 / A
  have hrec (k : ℕ) : G (k + 2) = G (k + 1) + G k := cast_gibonacci_add_two y z k
  have hstep (k : ℕ) : G (k + 4) = 3 * G (k + 2) - G k := by
    linear_combination hrec (k + 2) + hrec (k + 1) - hrec k
  have hg (k : ℕ) : g (k + 2) = 3 * g (k + 1) + (-1) * g k := by
    have h := hstep (2 * k + m)
    rw [show 2 * k + m + 4 = 2 * (k + 2) + m by omega,
      show 2 * k + m + 2 = 2 * (k + 1) + m by omega] at h
    simpa only [g, neg_one_mul, sub_eq_add_neg] using h
  have hg₁ : g 1 = b := by
    simp only [g, b, Nat.reduceMul, add_comm 2 m]
  have hg₂ : g 2 = 3 * b + a := by
    simpa only [g, a, b, Nat.reduceMul, add_comm 4 m, sub_eq_add_neg] using hstep m
  have hb : b ≠ 0 := by
    dsimp only [b, G]
    exact_mod_cast (gibonacci_pos_add_two y z hy hz hyz m).ne'
  have hCassini : G (m + 2) * G m - G (m + 1) ^ 2 =
      (-1 : ℂ) ^ (m + 1) * ((z : ℂ) ^ 2 - y * z - y ^ 2) := by
    have h := gibonacci_cassini_of_pos y z (m + 1) (by omega)
    rw [Nat.add_sub_cancel] at h
    dsimp only [G]
    exact_mod_cast h
  have hF' : F ^ 2 = a ^ 2 + 3 * a * b - (-1) * b ^ 2 := by
    dsimp only [a, b]
    linear_combination hF + hCassini + (G m - G (m + 2) - G (m + 1)) * hrec m
  have hB : B ≠ 0 := by
    intro hzero
    change -G m + F = 0 at hzero
    have hFm : F = G m := by linear_combination hzero
    rcases hm with hm | hm
    · obtain ⟨_, hlt⟩ := gibonacci_succ_pos_and_lt y z hy hz hyz (m - 1) (by omega)
      have hindex : m - 1 + 1 = m := Nat.sub_add_cancel (by omega)
      rw [hindex] at hlt
      have hprev : gibonacciNumber y z (m + 1) =
          gibonacciNumber y z m + gibonacciNumber y z (m - 1) := by
        have h := hrec (m - 1)
        rw [show m - 1 + 2 = m + 1 by omega, hindex] at h
        dsimp only [G] at h
        exact_mod_cast h
      have hnext : gibonacciNumber y z (m + 2) =
          gibonacciNumber y z (m + 1) + gibonacciNumber y z m := by
        exact_mod_cast cast_gibonacci_add_two y z m
      have hb_lt : gibonacciNumber y z (m + 2) < 3 * gibonacciNumber y z m := by
        omega
      have hb_ne : b ≠ 3 * G m := by
        dsimp only [b, G]
        exact_mod_cast hb_lt.ne
      rw [hFm] at hF'
      dsimp only [a] at hF'
      exact mul_ne_zero hb (sub_ne_zero.mpr hb_ne) (by linear_combination -hF')
    · exact hm hFm
  have hA : A ≠ 0 := by
    intro hzero
    change 3 * b + 2 * (a + F) = 0 at hzero
    have hFa : F = -(3 * b + 2 * a) / 2 := by
      linear_combination (1 / 2 : ℂ) * hzero
    rw [hFa] at hF'
    exact mul_ne_zero hb hb (by linear_combination (4 / 5 : ℂ) * hF')
  have hsourceA : G (m + 3) + G (m + 1) + 2 * F = A := by
    dsimp only [A, B, a, b]
    linear_combination hrec (m + 1) - 2 * hrec m
  have hscaled := scaledSum 3 (-1) a b F hF' (by norm_num) hb hB hA g hg₁ hg₂ hg n hn
  have hsum :
      (∑ c : Composition n, x ^ (n - c.length) *
        ∏ i : Fin c.length, (F * (c.blocksFun i : ℂ) - G m)) =
      compositionSum (weight a F x) n := by
    refine Finset.sum_congr rfl fun c _ => ?_
    simpa only [a, sub_eq_add_neg] using (weight_prod a F x c).symm
  change g n = (G (m + 3) + G (m + 1) + 2 * F) ^ (n - 1) / (b ^ ((n : ℤ) - 2) * B ^ n) * _
  rw [hsourceA]
  change g n = A ^ (n - 1) / (b ^ ((n : ℤ) - 2) * B ^ n) *
    (∑ c : Composition n, x ^ (n - c.length) *
      ∏ i : Fin c.length, (F * (c.blocksFun i : ℂ) - G m))
  rw [hsum, hscaled, ← mul_assoc, scaledSum_factor A b B hA hb hB n hn, one_mul]

end MetaMathlibExt
