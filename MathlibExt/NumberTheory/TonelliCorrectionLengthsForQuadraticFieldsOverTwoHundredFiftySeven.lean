/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Tonelli correction lengths over two hundred fifty-seven -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private instance prime257 : Fact (Nat.Prime 257) :=
  ⟨by decide⟩

private def a (e : Fin 128) : ZMod 257 :=
  3 ^ (2 * e.val + 1)

private def c (e : Fin 128) : ZMod 257 :=
  3 ^ e.val

private def visits (e : Fin 128) : List ℕ :=
  ((List.range 7).filter (fun k ↦ e.val.testBit k)).map (fun k ↦ 7 - k)

private def stageC (e : Fin 128) (j : ℕ) : ZMod 257 :=
  3 ^ (e.val % 2 ^ j)

private def scale (u : ZMod 257) (x : ZMod 257 × ZMod 257) : ZMod 257 × ZMod 257 :=
  (x.1, u * x.2)

private def prodQ (u : ZMod 257) (x y : ZMod 257 × ZMod 257) : ZMod 257 × ZMod 257 :=
  (x.1 * y.1 + u * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

private theorem finiteFacts :
    ((3 : ZMod 257) ^ 256 = 1 ∧ ∀ j : Fin 255, (3 : ZMod 257) ^ (j.val + 1) ≠ 1) ∧
      Function.Injective a ∧
        (∀ z : ZMod 257, z ≠ 0 → (¬(∃ b : ZMod 257, b ^ 2 = z) ↔ ∃ e : Fin 128, a e = z)) ∧
          (∀ e : Fin 128,
              stageC e 0 = 1 ∧ stageC e 7 = c e ∧ a e = 3 * (c e) ^ 2 ∧ c e ≠ 0 ∧ a e ≠ 0) ∧
            (∀ e : Fin 128,
                ∀ k : Fin 7,
                  if e.val.testBit k.val then
                    let i := 7 - k.val;
                    stageC e (k.val + 1) = stageC e k.val * 3 ^ (2 ^ (7 - i)) ∧
                      (a e) ^ (2 ^ i) = (3 * (stageC e k.val) ^ 2) ^ (2 ^ i) ∧
                        ∀ j ∈ List.range i,
                          (a e) ^ (2 ^ j) ≠ (3 * (stageC e k.val) ^ 2) ^ (2 ^ j)
                  else stageC e (k.val + 1) = stageC e k.val) ∧
              ((List.range 8).map
                    (fun i ↦ (List.finRange 128).countP (fun e ↦ (visits e).length == i))) =
                  [1, 7, 21, 35, 35, 21, 7, 1] ∧
                ((List.finRange 128).filter (fun e ↦ (visits e).length == 7)) = [127] ∧
                  a 127 = 86 ∧ c 127 = 171 ∧ visits 127 = [7, 6, 5, 4, 3, 2, 1] :=
  by repeat' apply And.intro <;> decide +kernel

private theorem signMaps (e : Fin 128) :
    (∀ v : ZMod 257 × ZMod 257, prodQ 3 v v = (a e, 0) ↔ v = (0, c e) ∨ v = (0, -c e)) ∧
      ∀ u ∈ [c e, -c e],
        Function.Bijective (scale u) ∧
          ∀ x y, scale u (prodQ (a e) x y) = prodQ 3 (scale u x) (scale u y) := by
  obtain ⟨_, _, none, vals, _⟩ := finiteFacts; obtain ⟨_, _, hc, hn, hp⟩ := vals e
  have ns : ¬∃ b : ZMod 257, b ^ 2 = a e := (none _ hp).mpr ⟨e, rfl⟩
  constructor
  · rintro ⟨x, y⟩; constructor
    · intro eq; obtain ⟨h, l⟩ := Prod.mk.inj eq; change x * x + 3 * y * y = a e at h;
      change x * y + y * x = 0 at l;
      have z : x = 0 ∨ y = 0 := by
        apply mul_eq_zero.mp
        apply (mul_left_cancel₀ (by decide : (2 : ZMod 257) ≠ 0)); linear_combination l
      rcases z with rfl | rfl
      · have t : y = c e ∨ y = -c e := by
          apply sq_eq_sq_iff_eq_or_eq_neg.mp; rw [hc] at h
          apply (mul_left_cancel₀ (by decide : (3 : ZMod 257) ≠ 0)); linear_combination h
        rcases t with rfl | rfl <;> simp
      · exact (ns ⟨x, by simpa [pow_two] using h⟩).elim
    · rintro (eq | eq) <;> cases eq <;> simp [prodQ, hc, pow_two, mul_assoc]
  · intro u hu; have w : u = c e ∨ u = -c e := by simpa using hu
    have un : u ≠ 0 := by rcases w with rfl | rfl <;> simp [hn]
    have hh : a e = 3 * u ^ 2 := by rcases w with rfl | rfl <;> simpa using hc
    constructor
    · constructor
      · rintro ⟨b, d⟩ ⟨f, g⟩ eq;
        exact
          Prod.ext (show b = f from congrArg Prod.fst eq)
            (mul_left_cancel₀ un (show u * d = u * g from congrArg Prod.snd eq))
      · rintro ⟨b, d⟩; use (b, d / u); simp [scale, un, mul_div_cancel₀]
    · rintro ⟨b, d⟩ ⟨f, g⟩; apply Prod.ext <;> simp [scale, prodQ, hh] <;> ring

/-- **Tonelli correction lengths over two hundred fifty-seven**

In $\mathbb F_{257}$, $3$ has order 256. The nonsquares are exactly $a=3^{2e+1}$,
$0\le e<128$, without repetition. Write $c_k=3^{e\bmod 2^k}$ for $0\le k\le7$.
When the coefficient of $2^k$ in $e$ is $1$, the least $i$ with
$a^{2^i}=(3c_k^2)^{2^i}$ is $7-k$, and $c_{k+1}=c_k3^{2^{7-i}}$.
When that coefficient is $0$, $c_{k+1}=c_k$. Thus the correction exponents are the decreasing
sequence of $7-k$ over those $k$ where the coefficient of $2^k$ in $e$ is $1$. The final scalar is
$3^e$. The multiplicities of lengths $0,1,\ldots,7$ are $1,7,21,35,35,21,7,1$. Only $a=86$ has
length seven, with final scalar 171. For $U^2=a$, $V^2=3$, the two possible images of $U$ are
$\pm3^e V$; both coordinate maps are bijective and preserve multiplication.

Source: H. W. Lenstra Jr., [Algorithms for finite fields](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1990c/art.pdf#page=5),
§3, p. 80. The correction sequences and their multiplicities at 257 are derived here. -/
public theorem tonelli_correction_lengths_for_quadratic_fields_over_two_hundred_fifty_seven :
    let a (e : Fin 128) : ZMod 257 := 3 ^ (2 * e.val + 1)
    let c (e : Fin 128) : ZMod 257 := 3 ^ e.val
    let visits (e : Fin 128) : List ℕ :=
      ((List.range 7).filter (fun k ↦ e.val.testBit k)).map (fun k ↦ 7 - k)
    let stageC (e : Fin 128) (j : ℕ) : ZMod 257 := 3 ^ (e.val % 2 ^ j)
    let scale (u : ZMod 257) (x : ZMod 257 × ZMod 257) : ZMod 257 × ZMod 257 := (x.1, u * x.2)
    let prodQ (u : ZMod 257) (x y : ZMod 257 × ZMod 257) : ZMod 257 × ZMod 257 :=
      (x.1 * y.1 + u * x.2 * y.2, x.1 * y.2 + x.2 * y.1)
    (((3 : ZMod 257) ^ 256 = 1 ∧ ∀ j : Fin 255, (3 : ZMod 257) ^ (j.val + 1) ≠ 1) ∧
        Function.Injective a ∧
          (∀ z : ZMod 257, z ≠ 0 → (¬(∃ b : ZMod 257, b ^ 2 = z) ↔ ∃ e : Fin 128, a e = z)) ∧
            (∀ e : Fin 128,
                stageC e 0 = 1 ∧ stageC e 7 = c e ∧ a e = 3 * (c e) ^ 2 ∧ c e ≠ 0 ∧ a e ≠ 0) ∧
              (∀ e : Fin 128,
                  ∀ k : Fin 7,
                    if e.val.testBit k.val then
                      let i := 7 - k.val;
                      stageC e (k.val + 1) = stageC e k.val * 3 ^ (2 ^ (7 - i)) ∧
                        (a e) ^ (2 ^ i) = (3 * (stageC e k.val) ^ 2) ^ (2 ^ i) ∧
                          ∀ j ∈ List.range i,
                            (a e) ^ (2 ^ j) ≠ (3 * (stageC e k.val) ^ 2) ^ (2 ^ j)
                    else stageC e (k.val + 1) = stageC e k.val) ∧
                ((List.range 8).map
                      (fun i ↦ (List.finRange 128).countP (fun e ↦ (visits e).length == i))) =
                    [1, 7, 21, 35, 35, 21, 7, 1] ∧
                  ((List.finRange 128).filter (fun e ↦ (visits e).length == 7)) = [127] ∧
                    a 127 = 86 ∧ c 127 = 171 ∧ visits 127 = [7, 6, 5, 4, 3, 2, 1]) ∧
      ∀ e : Fin 128,
        (∀ v : ZMod 257 × ZMod 257, prodQ 3 v v = (a e, 0) ↔ v = (0, c e) ∨ v = (0, -c e)) ∧
          ∀ u ∈ [c e, -c e],
            Function.Bijective (scale u) ∧
              ∀ x y, scale u (prodQ (a e) x y) = prodQ 3 (scale u x) (scale u y) := by
  intro a c visits stageC scale prodQ
  exact ⟨finiteFacts, signMaps⟩

end MetaMathlibExt
