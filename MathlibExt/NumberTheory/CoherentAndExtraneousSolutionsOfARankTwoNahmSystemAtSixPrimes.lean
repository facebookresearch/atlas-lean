/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Coherent and extraneous solutions of a rank-two Nahm system at six primes -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def cub {F : Type} [_i : Field F] (p : F × F) : Prop :=
  (1 - p.1) ^ 3 = p.1 ^ 8 * p.2 ∧ (1 - p.2) ^ 3 = p.1 * p.2 ^ 2

private def coh {F : Type} [_i : Field F] (p : F × F) : Prop :=
  ∃ t : F, 1 - p.1 = p.1 ^ 3 * t ∧ p.2 = p.1 * t ^ 3 ∧ 1 - p.2 = p.1 * t ^ 2

private def g {F : Type} [_i : Field F] (z t : F) : F :=
  t ^ 3 * (t + z) ^ 2 * (t ^ 2 * (t + z) - 1) - 1

private def forward {F : Type} [_i : Field F] (p : F × F) : F × F :=
  let t := (1 - p.1) / p.1 ^ 3;
  ((1 - p.2) / (p.1 * t ^ 2), t)

private def back {F : Type} [_i : Field F] (q : F × F) : F × F :=
  (1 / (q.2 ^ 2 * (q.2 + q.1)), q.2 / (q.2 + q.1))

private def par {F : Type} [_i : Field F] (q : F × F) : Prop :=
  q.1 ^ 3 = 1 ∧ g q.1 q.2 = 0

private def pr : Fin 6 → ℕ :=
  ![7, 13, 19, 31, 37, 43]

private def cnt : Fin 6 → ℕ :=
  ![3, 4, 3, 5, 6, 4]

private def yes : Fin 6 → ℕ :=
  ![2, 4, 2, 2, 2, 4]

private instance prime37 : Fact (Nat.Prime 37) :=
  ⟨by decide⟩

private theorem forwardOK {F : Type} [Field F] (p : F × F) (h : cub p) :
    par (forward p) ∧ back (forward p) = p ∧ (coh p ↔ (forward p).1 = 1) := by
  rcases p with ⟨x, y⟩; obtain ⟨h1, h2⟩ := h; change (1 - x) ^ 3 = x ^ 8 * y at h1;
  change (1 - y) ^ 3 = x * y ^ 2 at h2
  have hx : x ≠ 0 := by rintro rfl; norm_num at h1
  have hy : y ≠ 0 := by rintro rfl; norm_num at h2
  let t := (1 - x) / x ^ 3; let z := (1 - y) / (x * t ^ 2)
  have ht1 : 1 - x = x ^ 3 * t := by dsimp [t]; field_simp
  have ey : y = x * t ^ 3 := by
    apply mul_left_cancel₀ (pow_ne_zero 8 hx)
    linear_combination -h1 + ((1 - x) ^ 2 + (1 - x) * (x ^ 3 * t) + (x ^ 3 * t) ^ 2) * ht1
  have ht : t ≠ 0 := by intro hh; rw [hh] at ey; simp_all
  have ez : 1 - y = z * x * t ^ 2 := by dsimp [z]; field_simp
  have cz : z ^ 3 = 1 := by
    apply mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 3 hx) (pow_ne_zero 6 ht));
    rw [ez, ey] at h2; linear_combination h2
  have key : x * t ^ 2 * (t + z) = 1 := by linear_combination -ez - ey
  have hz : t + z ≠ 0 := by intro hh; rw [hh, mul_zero] at key; exact zero_ne_one key
  have xb : 1 / (t ^ 2 * (t + z)) = x :=
    (div_eq_iff (mul_ne_zero (pow_ne_zero 2 ht) hz)).mpr (by linear_combination -key)
  have yb : t / (t + z) = y := (div_eq_iff hz).mpr (by rw [ey]; linear_combination -t * key)
  change
    (z ^ 3 = 1 ∧ g z t = 0) ∧
      (1 / (t ^ 2 * (t + z)), t / (t + z)) = (x, y) ∧ (coh (x, y) ↔ z = 1)
  refine ⟨⟨cz, ?_⟩, Prod.ext xb yb, ?_⟩
  · rw [← xb] at ht1; unfold g; field_simp [ht, hz] at ht1; linear_combination ht1
  · constructor
    · rintro ⟨s, hx', _, he⟩; change 1 - x = x ^ 3 * s at hx';
      have st : s = t := mul_left_cancel₀ (pow_ne_zero 3 hx) (hx'.symm.trans ht1); subst s;
      unfold z; change 1 - y = x * t ^ 2 at he;
      rw [he, div_self (mul_ne_zero hx (pow_ne_zero 2 ht))]
    · intro h; exact ⟨t, ht1, ey, by simpa [h] using ez⟩

private theorem backOK {F : Type} [Field F] (q : F × F) (hq : par q) :
    cub (back q) ∧ forward (back q) = q := by
  rcases q with ⟨z, t⟩; obtain ⟨hz, hg⟩ := hq; change z ^ 3 = 1 at hz;
  change t ^ 3 * (t + z) ^ 2 * (t ^ 2 * (t + z) - 1) - 1 = 0 at hg
  have ht : t ≠ 0 := by rintro rfl; norm_num at hg
  have hs : t + z ≠ 0 := by intro h; rw [h] at hg; norm_num at hg
  let x := 1 / (t ^ 2 * (t + z)); let y := t / (t + z);
  have hx : x ≠ 0 := div_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero _ ht) hs)
  have h1 : 1 - x = x ^ 3 * t := by unfold x; field_simp [ht, hs]; linear_combination hg
  have h2 : y = x * t ^ 3 := by unfold x y; field_simp [ht, hs]
  have h3 : 1 - y = z * x * t ^ 2 := by unfold x y; field_simp [ht, hs]; ring
  change cub (x, y) ∧ forward (x, y) = (z, t); constructor
  · change (1 - x) ^ 3 = x ^ 8 * y ∧ (1 - y) ^ 3 = x * y ^ 2; rw [h1, h3, h2]; constructor
    · ring
    · linear_combination x ^ 3 * t ^ 6 * (hz)
  · have tval : (1 - x) / x ^ 3 = t := by rw [h1]; field_simp
    unfold forward; dsimp only; rw [tval, h3]; field_simp [hx, ht]

private instance nz (i : Fin 6) : NeZero (pr i) :=
  ⟨(by decide +kernel : ∀ j : Fin 6, pr j ≠ 0) i⟩

private instance primeP (i : Fin 6) : Fact (pr i).Prime :=
  ⟨(by decide +kernel : ∀ j : Fin 6, (pr j).Prime) i⟩

private def pts (i : Fin 6) : Finset (ZMod (pr i) × ZMod (pr i)) :=
  univ.filter (fun p ↦ (1 - p.1) ^ 3 = p.1 ^ 8 * p.2 ∧ (1 - p.2) ^ 3 = p.1 * p.2 ^ 2)

private theorem counts (i : Fin 6) :
    (pts i).card = cnt i ∧ ((pts i).filter (fun p ↦ (forward p).1 = 1)).card = yes i := by
  fin_cases i <;> decide +kernel

private theorem special :
    (univ.filter (fun t : ZMod 37 ↦ g (1 : ZMod 37) t = 0)) = { 10, 26 } ∧
      (univ.filter (fun t : ZMod 37 ↦ g (10 : ZMod 37) t = 0)) = { 4, 31, 32, 35 } ∧
        (univ.filter (fun t : ZMod 37 ↦ g (26 : ZMod 37) t = 0)) = ∅ :=
  by decide +kernel

/-- **Coherent and extraneous solutions of a rank-two Nahm system at six primes**

For the Nahm matrix $\begin{pmatrix}8/3&1/3\\1/3&2/3\end{pmatrix}$, consider the
cubed equations $(1-X)^3=X^8Y$ and $(1-Y)^3=XY^2$. A solution is **coherent** if
there exists $t$ with $1-X=X^3t$, $Y=Xt^3$ and $1-Y=Xt^2$. A solution of the cubed
equations is **extraneous** if no such $t$ exists. Set $t=(1-X)/X^3$ and
$z=(1-Y)/(Xt^2)$. Then $z^3=1$ and $g_z(t)=t^3(t+z)^2(t^2(t+z)-1)-1=0$. The inverse
is $X=1/(t^2(t+z))$, $Y=t/(t+z)$. Coherence is equivalent to $z=1$, and
$g_1(t)=(t^2+t+1)(t^6+2t^5-2t^3+t-1)$.

For $p=7,13,19,31,37,43$ the total counts are $3,4,3,5,6,4$ and the coherent counts
are $2,4,2,2,2,4$. At $37$ the extra four have $z=10$ and $t=4,31,32,35$, whereas
the coherent roots are $10,26$.

Source: Don Zagier, [The dilogarithm function](https://people.mpim-bonn.mpg.de/zagier/files/doi/10.1007/978-3-540-30308-4_1/fulltext.pdf#page=41),
chapter II, §3.A, p. 43, equation (25) and the rational-exponent example. The
elimination, branches, and finite counts are derived here. -/
public theorem coherent_and_extraneous_solutions_of_a_rank_two_nahm_system_at_six_primes :
    let cub {F : Type} [_i : Field F] (p : F × F) : Prop :=
      (1 - p.1) ^ 3 = p.1 ^ 8 * p.2 ∧ (1 - p.2) ^ 3 = p.1 * p.2 ^ 2
    let coh {F : Type} [_i : Field F] (p : F × F) : Prop :=
      ∃ t : F, 1 - p.1 = p.1 ^ 3 * t ∧ p.2 = p.1 * t ^ 3 ∧ 1 - p.2 = p.1 * t ^ 2
    let g {F : Type} [_i : Field F] (z t : F) : F :=
      t ^ 3 * (t + z) ^ 2 * (t ^ 2 * (t + z) - 1) - 1
    let forward {F : Type} [_i : Field F] (p : F × F) : F × F :=
      let t := (1 - p.1) / p.1 ^ 3;
      ((1 - p.2) / (p.1 * t ^ 2), t)
    let back {F : Type} [_i : Field F] (q : F × F) : F × F :=
      (1 / (q.2 ^ 2 * (q.2 + q.1)), q.2 / (q.2 + q.1))
    let par {F : Type} [_i : Field F] (q : F × F) : Prop := q.1 ^ 3 = 1 ∧ g q.1 q.2 = 0
    let pr : Fin 6 → ℕ := ![7, 13, 19, 31, 37, 43]
    let cnt : Fin 6 → ℕ := ![3, 4, 3, 5, 6, 4]
    let yes : Fin 6 → ℕ := ![2, 4, 2, 2, 2, 4]
    letI : Fact (Nat.Prime 37) := ⟨by decide⟩;
    (∀ (F : Type) [_i : Field F],
        (∀ p : F × F,
            cub p → par (forward p) ∧ back (forward p) = p ∧ (coh p ↔ (forward p).1 = 1)) ∧
          (∀ q : F × F, par q → cub (back q) ∧ forward (back q) = q) ∧
            ∀ t : F, g 1 t = (t ^ 2 + t + 1) * (t ^ 6 + 2 * t ^ 5 - 2 * t ^ 3 + t - 1)) ∧
      (∀ i : Fin 6,
          letI : Fact (Nat.Prime (pr i)) := ⟨by fin_cases i <;> decide⟩;
          let P :=
            univ.filter
              (fun p : ZMod (pr i) × ZMod (pr i) ↦
                (1 - p.1) ^ 3 = p.1 ^ 8 * p.2 ∧ (1 - p.2) ^ 3 = p.1 * p.2 ^ 2);
          P.card = cnt i ∧ (P.filter (fun p ↦ (forward p).1 = 1)).card = yes i) ∧
        (univ.filter (fun t : ZMod 37 ↦ g (1 : ZMod 37) t = 0)) = { 10, 26 } ∧
          (univ.filter (fun t : ZMod 37 ↦ g (10 : ZMod 37) t = 0)) = { 4, 31, 32, 35 } ∧
            (univ.filter (fun t : ZMod 37 ↦ g (26 : ZMod 37) t = 0)) = ∅ := by
  intro cub coh g forward back par pr cnt yes
  exact ⟨fun _ _ ↦ ⟨forwardOK, backOK, fun t ↦ by dsimp only [g]; ring⟩, counts, special⟩

end MetaMathlibExt
