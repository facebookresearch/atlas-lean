/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# Three evaluations of a three-adic Iwasawa series
-/
namespace IwasawaThreeJets
open Finset Filter
private abbrev P :=
  ℤ_[3]

private abbrev R :=
  ZMod 27

private def ys (i : Fin 3) : Fin 3 → ℤ :=
  ![![0, -6, 24], ![0, -72, 864], ![6, -36, -960]] i

private def xs : Fin 3 → ℕ :=
  ![0, 3, 15]

private def linR (b c d x : R) : R :=
  b + c * x + d * x ^ 2

private noncomputable def red : P →+* R :=
  PadicInt.toZModPow 3

private lemma conv (a : ℕ → P) (x : ℕ) (hx : (x : R) ^ 3 = 0) (y : P)
    (h : HasSum (fun n => a n * (x : P) ^ n) y) :
    red y = linR (red (a 0)) (red (a 1)) (red (a 2)) x := by
  let s (m : ℕ) : P := ∑ i ∈ range m, a i * (x : P) ^ i
  have tr : Tendsto s atTop (nhds y) := h.tendsto_sum_nat
  obtain ⟨m, hm⟩ := Metric.tendsto_atTop.mp tr ((3 : ℝ) ^ (-(3 : ℤ))) (by positivity)
  let k := max m 3; have small := hm k (le_max_left ..); rw [dist_eq_norm] at small
  have zero : s k - y ∈ RingHom.ker red := by
    rw [show RingHom.ker red = Ideal.span {((3 : ℕ) : P) ^ 3} from
        PadicInt.ker_toZModPow 3]
    exact ((s k - y).norm_le_pow_iff_mem_span_pow 3).mp small.le
  have e : red (s k) = red y :=
    sub_eq_zero.mp ((map_sub red _ _).symm.trans (RingHom.mem_ker.mp zero))
  rw [← e]; dsimp [s]; rw [map_sum]; simp only [map_mul, map_pow, map_natCast]
  have tail (i : ℕ) (hi : 3 ≤ i) : (x : R) ^ i = 0 := by
    rw [← Nat.sub_add_cancel hi, pow_add, hx, mul_zero]
  rw [←
    sum_subset (range_mono (le_max_right m 3))
      (fun i _ hi => by rw [tail i (by simpa using hi), mul_zero])]
  simp [sum_range_succ, linR]

private lemma unitTest (x : P) : (3 : P) ∣ x ↔ (red x).val % 3 = 0 := by
  have e : PadicInt.toZModPow 1 x = ZMod.cast (R := ZMod (3 ^ 1)) (red x) :=
    (PadicInt.cast_toZModPow 1 3 (by decide) x).symm
  have z : ∀ r : R, (ZMod.cast (R := ZMod (3 ^ 1)) r = 0 ↔ r.val % 3 = 0) := by
    decide +kernel
  rw [← z, ← e, ← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton,
    pow_one]
  norm_num

private def l (i : Fin 3) : ℕ :=
  ![1, 2, 1] i

private lemma finiteCheck :
    ∀ i : Fin 3,
      ∀ c d : R,
        (∀ j : Fin 3, linR (ys i 0) c d (xs j) = ys i j) →
          c.val % 9 = ![7, 6, 4] i ∧ d.val % 3 = ![0, 2, 0] i :=
  by decide +kernel

/-- **Three-adic Iwasawa invariants from three interpolation values.**
For $f(T)=\sum_{n\ge0}a_nT^n$ with coefficients in $\mathbf Z_3$, take its values
at $T=0,3,15$, that is, $T=4^s-1$ for $s=0,1,2$. If the values are respectively
$0,-6,24$, then $a_1\equiv7\pmod9$, $a_2\equiv0\pmod3$ and $\lambda=1$.
For $0,-72,864$ the residues are $6,2$ and $\lambda=2$; for $6,-36,-960$
they are $4,0$ and $\lambda=1$. In each case $\mu=0$: there is a unit coefficient,
and $\lambda$ is the least index of one. The identification of the series with
branches for $\mathbf Q(\sqrt{-2})$, $\mathbf Q(\sqrt{-35})$ and
$\mathbf Q(\sqrt{-31})$ is an arithmetic input, not a consequence of interpolation.

Reduction modulo $27$ kills every term of degree at least three at the three
arguments. Subtracting the constant value, then five times the first difference
from the second, gives $3(a_1+3a_2)$ and $180a_2$. These operations and the
change of coefficient $a_1\mapsto a_1+3a_2$ are invertible; $180=9\cdot20$
with $20$ a three-adic unit. The elementary divisors at three are $1,3,9$.
Modulo nine the second case cannot be distinguished from either $T(T-3)$ or
$9T$, which have different Iwasawa invariants.

Source: posed as exercises in R. Harron, [p-adic L-functions: the known and unknown](https://swc-math.github.io/aws/2018/2018HarronProblems.pdf#page=5),
Problem 1.10(i)–(iii), p. 5, with the invariants defined in Problem 1.2(ii), p. 2.
The precision and coefficient residues are derived here. -/
public theorem three_adic_iwasawa_invariants_from_three_interpolation_values :
    let X : Fin 3 → ℕ := ![0, 3, 15]
    let Y (i : Fin 3) : Fin 3 → ℤ := ![![0, -6, 24], ![0, -72, 864], ![6, -36, -960]] i
    let L : Fin 3 → ℕ := ![1, 2, 1]
    (∀ i : Fin 3,
        ∀ a : ℕ → ℤ_[3],
          (∀ j : Fin 3, HasSum (fun n => a n * (X j : ℤ_[3]) ^ n) (Y i j : ℤ_[3])) →
            (PadicInt.toZModPow 3 (a 1)).val % 9 = ![7, 6, 4] i ∧
              (PadicInt.toZModPow 3 (a 2)).val % 3 = ![0, 2, 0] i ∧
                ¬((3 : ℤ_[3]) ∣ a (L i)) ∧ ∀ n < L i, (3 : ℤ_[3]) ∣ a n) ∧
      (∀ b c d : ℤ,
          let f (x : ℤ) := b + c * x + d * x ^ 2
          f 3 - f 0 = 3 * (c + 3 * d) ∧ f 15 - f 0 - 5 * (f 3 - f 0) = 180 * d) ∧
        (∀ j : Fin 3,
          let t : ZMod 9 := X j
          t * (t - 3) = Y 1 j ∧ 9 * t = Y 1 j) := by
  intro X Y L; refine ⟨?_, fun b c d => by dsimp; constructor <;> ring, by decide +kernel⟩
  intro i a hy
  have e (j : Fin 3) : linR (red (a 0)) (red (a 1)) (red (a 2)) (xs j) = ys i j := by
    rw [← conv a _ ((by decide +kernel : ∀ j : Fin 3, (xs j : R) ^ 3 = 0) j) _ (hy j),
      map_intCast]
    rfl
  have z : red (a 0) = (ys i 0 : R) := by simpa [linR, xs] using e 0
  have d := finiteCheck i (red (a 1)) (red (a 2)) (fun j => z ▸ e j)
  refine ⟨d.1, d.2, ?_, ?_⟩
  · rw [unitTest]; obtain ⟨dd, ee⟩ := d; fin_cases i <;> dsimp [L] at dd ee ⊢ <;> omega
  · intro n hn; rw [unitTest]; obtain ⟨dd, ee⟩ := d
    fin_cases i <;> dsimp [L] at hn dd ee <;> interval_cases n <;>
      first
      | (rw [z]; decide)
      | omega


end IwasawaThreeJets
