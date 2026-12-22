/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic

/-!
# A nilpotent Fibonacci matrix step at factorial precision
-/

namespace FibonacciStepMatrix
open Nat Matrix
private abbrev s : ℕ :=
  1881169920000

private abbrev modulus : ℕ :=
  2 * s * factorial 36

private abbrev R :=
  ZMod modulus

private abbrev Mat :=
  Matrix (Fin 2) (Fin 2) R

private def Q : Mat :=
  !![1, 1; 1, 0]

private def fast {G : Type*} [Monoid G] (g : G) : ℕ → G :=
  Nat.binaryRec 1 fun b _ x => if b then x * x * g else x * x

private lemma fast_eq {G : Type*} [Monoid G] (g : G) (n : ℕ) : fast g n = g ^ n := by
  refine Nat.binaryRec ?_ ?_ n
  · simp [fast]
  · intro b k ih; rw [fast, Nat.binaryRec_eq]
    · change (if b then fast g k * fast g k * g else fast g k * fast g k) = _; rw [ih]
      cases b <;> simp [Nat.bit, show 2 * k = k + k by omega, pow_add, pow_succ]
    · simp

private def D : Mat :=
  fast Q s - 1

private def scalar : R :=
  1051481158617780232852993361039479991269588992000000000

private abbrev val : ℕ :=
  278448320723797036884524246261171522784966

private lemma step : Q ^ s = 1 + D := by rw [D, fast_eq]; abel

private lemma entries :
    D 0 0 = 349766527731117400326615081658977527141283163422720000 ∧
      D 0 1 = 1047617210440239227944595051154376665247345334845440000 ∧
        D 1 0 = D 0 1 ∧ D 1 1 = D 0 0 - D 0 1 :=
  by decide +kernel

private lemma square : D ^ 2 = scalar • (1 : Mat) := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private lemma non : D ^ 2 ≠ 0 := by
  intro h; have e := congrArg (fun X : Mat => X 0 0) h
  rw [square] at e; exact (by decide : (scalar • (1 : Mat)) 0 0 ≠ (0 : Mat) 0 0) e

private lemma cube : D ^ 3 = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide +kernel

private lemma expand (k : ℕ) : Q ^ (k * s) = 1 + k • D + k.choose 2 • D ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have d : D ^ 2 * D = 0 := (pow_succ D 2).symm.trans cube
    rw [Nat.succ_mul, pow_add, ih, step]
    simp only [mul_add, add_mul, one_mul, mul_one, smul_mul_assoc, ← pow_two, d,
      smul_zero, add_zero, Nat.choose_succ_succ, Nat.choose_one_right, add_nsmul,
      succ_nsmul]
    abel

private lemma fibEntries (n : ℕ) :
    (Q ^ n) 0 0 = (fib (n + 1) : R) ∧ (Q ^ n) 0 1 = (fib n : R) := by
  induction n with
  | zero => norm_num [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ]
    simp only [Matrix.mul_apply, Fin.sum_univ_two, ih.1, ih.2]
    change _ * 1 + _ * 1 = _ ∧ _ * 1 + _ * 0 = _; rw [fib_add_two]; push_cast
    constructor <;> ring

private lemma off (k : ℕ) : fib (k * s) ≡ k * fib s [MOD modulus] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp; push_cast
  have a := congrArg (fun x : Mat => x 0 1) (expand k)
  have b := congrArg (fun x : Mat => x 0 1) step
  change (Q ^ (k * s)) 0 1 = _ at a; change (Q ^ s) 0 1 = _ at b
  have o : (1 : Mat) 0 1 = 0 := rfl; have z : (D ^ 2) 0 1 = 0 := by rw [square]; rfl
  simp only [Matrix.add_apply, Matrix.smul_apply, o, z, smul_zero, add_zero,
    zero_add] at a b
  exact
    (fibEntries (k * s)).2.symm.trans
      (a.trans (by rw [← b, (fibEntries s).2, nsmul_eq_mul]))

private lemma fs : fib s ≡ 2 * s * val [MOD modulus] := by
  apply (ZMod.natCast_eq_natCast_iff ..).mp
  have a := congrArg (fun x : Mat => x 0 1) step
  change (Q ^ s) 0 1 = (1 : Mat) 0 1 + D 0 1 at a
  rw [show (1 : Mat) 0 1 = 0 from rfl, zero_add] at a
  exact (fibEntries s).2.symm.trans (a.trans (entries.2.1.trans (by decide +kernel)))

private lemma quotientAux (n : ℕ) (h : n ≡ 2 * s * val [MOD modulus]) :
    2 * s ∣ n ∧ n / (2 * s) % factorial 36 = val := by
  have a : 2 * s ∣ modulus := dvd_mul_right ..; have d := h.of_dvd a
  have b : 2 * s ∣ n :=
    Nat.modEq_zero_iff_dvd.mp (d.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right ..)))
  refine ⟨b, ?_⟩
  have e := Nat.mod_add_div n modulus
  have r : n % modulus = 1047617210440239227944595051154376665247345334845440000 := h
  rw [r] at e
  change
    1047617210440239227944595051154376665247345334845440000 +
        1399565313595784660144358248875901602234368000000000000 * (n / modulus) =
      n at e
  change
    (n / 3762339840000) % 371993326789901217467999448150835200000000 =
      278448320723797036884524246261171522784966
  omega

/-- **A Fibonacci step with nilpotence order three.**
Let $s=2^{16}\cdot3^8\cdot5^4\cdot7=1881169920000$, $M=2s\cdot36!$, and let
$Q=\begin{pmatrix}1&1\\1&0\end{pmatrix}$. Over $\mathbb Z/M\mathbb Z$ put $D=Q^s-I$. Its square is
$cI$, where the nonzero residue is $c=1051481158617780232852993361039479991269588992000000000$, and
$D^3=0$. Thus, for every $k\ge0$, $Q^{ks}=I+kD+\binom{k}{2}D^2$ and $F_{ks}=kF_s\pmod M$. The
integer $F_s$ is divisible by $2s$, and
$F_s/(2s)=278448320723797036884524246261171522784966\pmod{36!}$.

Source: H. W. Lenstra, Jr., [Profinite Fibonacci numbers](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/2006a/art.pdf#page=19),
p. 17, equation (7). The article computes the Fibonacci residue at this
precision. The matrix identities are derived from finite arithmetic. -/
public theorem nilpotent_fibonacci_step_at_the_thirty_six_factorial_precision :
    let s : ℕ := 1881169920000
    let M := 2 * s * factorial 36
    let Q : Matrix (Fin 2) (Fin 2) (ZMod (2 * 1881169920000 * factorial 36)) :=
      !![1, 1; 1, 0]
    let D := Q ^ s - 1
    s = 2 ^ 16 * 3 ^ 8 * 5 ^ 4 * 7 ∧
      D ^ 3 = 0 ∧
        D ^ 2 ≠ 0 ∧
          (∃ a : ZMod (2 * 1881169920000 * factorial 36),
              D ^ 2 =
                a •
                  (1 :
                    Matrix (Fin 2) (Fin 2) (ZMod (2 * 1881169920000 * factorial 36)))) ∧
            (∀ k : ℕ,
                Q ^ (k * s) = 1 + k • D + k.choose 2 • D ^ 2 ∧
                  fib (k * s) ≡ k * fib s [MOD M]) ∧
              2 * s ∣ fib s ∧
                fib s / (2 * s) % factorial 36 =
                  278448320723797036884524246261171522784966 := by
  intro s' m' q d
  let P (B : Mat) : Prop :=
    B ^ 3 = 0 ∧
      B ^ 2 ≠ 0 ∧
        (∃ a : R, B ^ 2 = a • (1 : Mat)) ∧
          (∀ k : ℕ,
              Q ^ (k * s) = 1 + k • B + k.choose 2 • B ^ 2 ∧
                fib (k * s) ≡ k * fib s [MOD modulus]) ∧
            2 * s ∣ fib s ∧ fib s / (2 * s) % factorial 36 = val
  have core : P D :=
    ⟨cube, non, ⟨scalar, square⟩, fun k => ⟨expand k, off k⟩, quotientAux _ fs⟩
  have eq : D = Q ^ s - 1 := congrArg (fun x : Mat => x - 1) (fast_eq Q s)
  constructor
  · decide
  · have qi : q = Q := rfl
    have si : s' = s := rfl
    have same : d = D := by dsimp only [d]; rw [qi, si]; exact eq.symm
    rw [same, qi, si]
    exact core


end FibonacciStepMatrix
