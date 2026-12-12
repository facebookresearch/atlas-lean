/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
public import Mathlib.GroupTheory.Torsion
import Mathlib.GroupTheory.SpecificGroups.KleinFour
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Rational torsion on congruent-number curves

In the coordinate $u=x/n$ the duplication formula is independent of $n$. At an affine
point off the $x$-axis, one doubling makes $|u|_2>1$. Every subsequent doubling then
multiplies $|u|_2$ by four. Such a point cannot have finite order.

## References

* Keith Conrad, [*The congruent number problem*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/congnumber.pdf),
  §4, paragraph after Remark 4.2 (the three points with ordinate zero), and Remark 4.10,
  p. 12 (infinite order off the $x$-axis).
* Larry Rolen, [*Modular Forms Lecture 8: Torsion Points on the Congruent Number Elliptic
  Curves*](https://math.vanderbilt.edu/rolenl/ModularFormsLecture8.pdf), Fall 2020,
  theorem and beginning of proof, p. 1.
-/

namespace WeierstrassCurve.Affine

open IsAbsoluteValue

local notation "N₂" => padicNorm 2

private lemma norm_two : N₂ 2 = 1 / 2 := by simpa using padicNorm.padicNorm_p (p := 2) (by decide)

-- A rational 2-adic unit has odd numerator and denominator, whose squares agree modulo four.
private lemma norm_unit_sq_sub_one {u : ℚ} (hu : N₂ u = 1) : N₂ (u ^ 2 - 1) ≤ 1 / 4 := by
  have hd : (u.den : ℚ) ≠ 0 := by exact_mod_cast u.den_ne_zero
  have he : N₂ u.num = N₂ u.den := by
    rwa [← u.num_div_den, padicNorm.div, div_eq_iff (padicNorm.ne_zero hd), one_mul] at hu
  have hd' : ¬2 ∣ u.den := by
    intro hd₂
    have hn₂ : (2 : ℤ) ∣ u.num := by
      by_contra hn
      exact (padicNorm.nat_eq_one_iff (p := 2) u.den).mp
        (he.symm.trans ((padicNorm.int_eq_one_iff _).mpr hn)) hd₂
    have hg : 2 ∣ u.num.natAbs.gcd u.den := Nat.dvd_gcd (Int.natCast_dvd.mp hn₂) hd₂
    rw [u.reduced.gcd_eq_one] at hg
    exact (by decide : ¬ 2 ∣ 1) hg
  have hdn := (padicNorm.nat_eq_one_iff (p := 2) u.den).mpr hd'
  have hn' := (padicNorm.int_eq_one_iff (p := 2) u.num).mp (he.trans hdn)
  have ha : Odd u.num := by rwa [← Int.not_even_iff_odd, even_iff_two_dvd]
  have hb : Odd (u.den : ℤ) := by
    rw [← Int.not_even_iff_odd, even_iff_two_dvd]
    exact_mod_cast hd'
  have hmod : (4 : ℤ) ∣ u.num ^ 2 - (u.den : ℤ) ^ 2 := by
    rw [Int.dvd_iff_emod_eq_zero, Int.sub_emod, Int.sq_emod_four_eq_one_of_odd ha,
      Int.sq_emod_four_eq_one_of_odd hb]; decide
  have hn := (padicNorm.dvd_iff_norm_le (p := 2) (n := 2)).mp hmod
  have heq : u ^ 2 - 1 = ((u.num ^ 2 - (u.den : ℤ) ^ 2 : ℤ) : ℚ) / (u.den : ℚ) ^ 2 := by
    nth_rw 1 [← u.num_div_den]
    push_cast; field_simp
  rw [heq, padicNorm.div, abv_pow N₂, hdn, one_pow, div_one]
  norm_num at hn ⊢
  exact hn

private def dup (u : ℚ) := (u ^ 2 + 1) ^ 2 / (4 * u * (u ^ 2 - 1))

private lemma norm_dup_eq {u : ℚ} (hu : 1 < N₂ u) : N₂ (dup u) = 4 * N₂ u := by
  have hs : 1 < N₂ (u ^ 2) := by rw [abv_pow N₂]; nlinarith
  have hp : N₂ (u ^ 2 + 1) = N₂ u ^ 2 := by
    rw [padicNorm.add_eq_max_of_ne (by simpa using hs.ne'), padicNorm.one, max_eq_left hs.le,
      abv_pow N₂]
  have hm : N₂ (u ^ 2 - 1) = N₂ u ^ 2 := by
    rw [sub_eq_add_neg, padicNorm.add_eq_max_of_ne (by simpa using hs.ne'), padicNorm.neg,
      padicNorm.one, max_eq_left hs.le, abv_pow N₂]
  rw [dup, padicNorm.div, padicNorm.mul, padicNorm.mul, abv_pow N₂, hp, hm,
    show (4 : ℚ) = 2 ^ 2 by norm_num, abv_pow N₂, norm_two]
  field_simp

private lemma one_lt_norm_dup {u : ℚ} (hu : u ≠ 0) (hs : u ^ 2 - 1 ≠ 0) : 1 < N₂ (dup u) := by
  have hup := (padicNorm.nonneg (p := 2) u).lt_of_ne (padicNorm.ne_zero hu).symm
  rcases lt_trichotomy (N₂ u) 1 with h | h | h
  · have hsq : N₂ (u ^ 2) < 1 := by rw [abv_pow N₂]; nlinarith
    have hp : N₂ (u ^ 2 + 1) = 1 := by
      rw [padicNorm.add_eq_max_of_ne (by simpa using hsq.ne), padicNorm.one, max_eq_right hsq.le]
    have hm : N₂ (u ^ 2 - 1) = 1 := by
      rw [sub_eq_add_neg, padicNorm.add_eq_max_of_ne (by simpa using hsq.ne), padicNorm.neg,
        padicNorm.one, max_eq_right hsq.le]
    rw [dup, padicNorm.div, padicNorm.mul, padicNorm.mul, abv_pow N₂, hp, hm,
      show (4 : ℚ) = 2 ^ 2 by norm_num, abv_pow N₂, norm_two, lt_div_iff₀ (by positivity)]
    linarith
  · have hm := norm_unit_sq_sub_one h
    have hp : N₂ (u ^ 2 + 1) = 1 / 2 := by
      rw [show u ^ 2 + 1 = (u ^ 2 - 1) + 2 by ring, padicNorm.add_eq_max_of_ne
        (by rw [norm_two]; linarith), norm_two, max_eq_right (by linarith)]
    have hmpos := (padicNorm.nonneg (p := 2) (u ^ 2 - 1)).lt_of_ne (padicNorm.ne_zero hs).symm
    rw [dup, padicNorm.div, padicNorm.mul, padicNorm.mul, abv_pow N₂, hp, h,
      show (4 : ℚ) = 2 ^ 2 by norm_num, abv_pow N₂, norm_two, lt_div_iff₀ (by positivity)]
    linarith
  · rw [norm_dup_eq h]; linarith

local notation "E" n => (⟨0, 0, 0, -(n : ℚ) ^ 2, 0⟩ : Affine ℚ)

-- Infinity is given height zero here; the remaining points use the normalized abscissa.
private noncomputable def normX (n : ℚ) : Point (E n) → ℚ
  | .zero => 0
  | .some x _ _ => N₂ (x / n)

private lemma coordinates {n x y : ℚ} (h : Nonsingular (E n) x y) :
    y ^ 2 = x * (x - n) * (x + n) := by
  have he := (equation_iff ..).mp h.1
  simp at he
  linear_combination he

private lemma double_norm {n x y : ℚ} (hn : n ≠ 0) (hy : y ≠ 0) (h : Nonsingular (E n) x y) :
    normX n (Point.some x y h + Point.some x y h) = N₂ (dup (x / n)) := by
  have hneg : y ≠ negY (E n) x y := by
    simp only [negY, zero_mul, sub_zero]
    exact fun e ↦ hy (by linarith)
  have hrep := congrFun (Point.xRep_add_self_of_Y_ne h hneg) 0
  rw [Point.add_self_of_Y_ne hneg] at hrep ⊢
  change N₂ (_ / n) = _
  congr 1
  change addX _ _ _ _ = _ at hrep
  rw [hrep]
  dsimp [dup, b₂, b₄, b₆, b₈]
  ring_nf
  field_simp

private lemma normX_double_gt_one {n x y : ℚ} (hn : n ≠ 0) (hy : y ≠ 0)
    (h : Nonsingular (E n) x y) : 1 < normX n (Point.some x y h + Point.some x y h) := by
  rw [double_norm hn hy h]
  have hprod : x * (x - n) * (x + n) ≠ 0 := (coordinates h) ▸ pow_ne_zero 2 hy
  apply one_lt_norm_dup (div_ne_zero (left_ne_zero_of_mul (left_ne_zero_of_mul hprod)) hn)
  intro e
  apply hprod
  field_simp at e
  linear_combination x * e

private lemma roots {n x : ℚ} (h : Nonsingular (E n) x 0) : x = 0 ∨ x = n ∨ x = -n := by
  have he := (coordinates h).symm
  simpa [mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, or_assoc] using he

private lemma normX_double_large {n : ℚ} (hn : n ≠ 0) {P : Point (E n)} (hP : 1 < normX n P) :
    normX n (P + P) = 4 * normX n P := by
  cases P with
  | zero => norm_num [normX] at hP
  | some x y h =>
    have hy : y ≠ 0 := by
      rintro rfl
      rcases roots h with rfl | rfl | rfl <;> norm_num [normX, hn] at hP
    exact (double_norm hn hy h).trans (norm_dup_eq hP)

/-- **Affine rational torsion on a congruent-number curve.** For nonzero rational $n$, an
  affine nonsingular rational point $(x,y)$ on $y^2=x^3-n^2x$ has finite order if and only
  if $y=0$ and $x$ is one of $0,n,-n$.

Source: Conrad, *The congruent number problem*, §4, paragraph following Remark 4.2 (the
points with $y=0$) and Remark 4.10 (states the only-if direction for positive rational $n$);
the source does not state the converse or the case $n<0$. -/
public theorem isOfFinAddOrder_some_congruentNumberCurve_iff {n x y : ℚ} (hn : n ≠ 0)
    (h : Nonsingular (E n) x y) : IsOfFinAddOrder (Point.some x y h) ↔
      y = 0 ∧ (x = 0 ∨ x = n ∨ x = -n) := by
  constructor
  · intro ht
    suffices hy : y = 0 by subst y; exact ⟨rfl, roots h⟩
    by_contra hy
    let S := AddSubmonoid.multiples (Point.some x y h)
    have hS : (S : Set (Point (E n))).Finite := ht.finite_multiples
    have h₂ : Point.some x y h + Point.some x y h ∈ S := ⟨2, two_nsmul _⟩
    obtain ⟨Q, hQ, hmax⟩ := hS.toFinset.exists_max_image (normX n) ⟨_, hS.mem_toFinset.mpr h₂⟩
    have hlarge := (normX_double_gt_one hn hy h).trans_le (hmax _ (hS.mem_toFinset.mpr h₂))
    have hbound := hmax (Q + Q) (hS.mem_toFinset.mpr <| S.add_mem (hS.mem_toFinset.mp hQ)
      (hS.mem_toFinset.mp hQ))
    rw [normX_double_large hn hlarge] at hbound
    linarith
  · rintro ⟨rfl, _⟩
    exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨2, by decide,
      (two_nsmul _).trans (Point.add_self_of_Y_eq (by simp [negY]))⟩

/-- **Klein four torsion on a congruent-number curve.** For nonzero rational $n$, the rational
  torsion subgroup of $y^2=x^3-n^2x$ has order four and is isomorphic to the product of two
  cyclic groups of order two.

Source: Rolen, *Modular Forms Lecture 8*, theorem on p. 1; this is its rational-parameter
form, derived here. See also Conrad, *The congruent number problem*, §4, Remark 4.10. -/
public theorem rationalTorsion_congruentNumberCurve_structure (n : ℚ) (hn : n ≠ 0) :
    Nat.card (AddCommGroup.torsion (Point (E n))) = 4 ∧
      Nonempty (AddCommGroup.torsion (Point (E n)) ≃+ ZMod 2 × ZMod 2) := by
  classical
  let T := AddCommGroup.torsion (Point (E n))
  have h₀ : Nonsingular (E n) 0 0 := by simp [nonsingular_iff, equation_iff, hn]
  have hp : Nonsingular (E n) n 0 := by
    rw [nonsingular_iff, equation_iff]
    simp
    constructor <;> ring_nf
    simp [hn]
  have hm : Nonsingular (E n) (-n) 0 := by
    rw [nonsingular_iff, equation_iff]
    simp
    constructor <;> ring_nf
    simp [hn]
  let S : Finset (Point (E n)) := {0, Point.some 0 0 h₀, Point.some n 0 hp, Point.some (-n) 0 hm}
  have hs : ∀ P : Point (E n), P ∈ T ↔ P ∈ S := by
    rintro (_ | ⟨x, y, h⟩)
    · simp [T, S, ← Point.zero_def]
    · change IsOfFinAddOrder (Point.some x y h) ↔ _
      rw [isOfFinAddOrder_some_congruentNumberCurve_iff hn h]
      simp [S, Point.some_ne_zero, Point.some.injEq]; tauto
  have hc : Nat.card T = 4 := by
    rw [Nat.card_congr (Equiv.subtypeEquivRight hs), Nat.card_eq_fintype_card, Fintype.card_coe]
    have hne : n ≠ -n := fun he ↦ hn (by linarith)
    dsimp [S]
    repeat rw [Finset.card_insert_of_notMem]
    all_goals simp [Point.some.injEq, hn, hn.symm, hne]
  have htwo (P : T) : 2 • P = 0 := by
    apply Subtype.ext
    change 2 • (P : Point (E n)) = 0
    rcases P with ⟨_ | ⟨x, y, h⟩, hP⟩
    · simp [← Point.zero_def]
    · obtain ⟨rfl, _⟩ := (isOfFinAddOrder_some_congruentNumberCurve_iff hn h).mp hP
      exact (two_nsmul _).trans (Point.add_self_of_Y_eq (by simp [negY]))
  have : IsAddKleinFour T := by
    refine ⟨hc, Nat.dvd_antisymm (AddMonoid.exponent_dvd_iff_forall_nsmul_eq_zero.mpr htwo) ?_⟩
    let Q : T := ⟨Point.some 0 0 h₀, (hs _).mpr (by simp [S])⟩
    have ho : addOrderOf Q = 2 := addOrderOf_eq_prime (htwo Q) (fun e ↦
      Point.some_ne_zero h₀ (congrArg Subtype.val e))
    simpa only [ho] using addOrderOf_dvd_of_nsmul_eq_zero (AddMonoid.exponent_nsmul_eq_zero Q)
  exact ⟨hc, IsAddKleinFour.nonempty_addEquiv⟩

/-- **The four rational torsion points of the congruent-number curve.** For a positive
squarefree integer $n$, the rational torsion subgroup of $y^2=x^3-n^2x$ has order four
and is isomorphic to $\mathbb Z/2\mathbb Z\times\mathbb Z/2\mathbb Z$. Its affine members
are exactly the points with $y=0$ and $x\in\{0,n,-n\}$; the remaining member is infinity.
Rolen, *Modular Forms Lecture 8*, theorem on p. 1, gives the group without requiring
squarefreeness; it is retained here as the congruent-number convention. -/
public theorem rationalTorsion_congruentNumberCurve (n : ℕ) (hn : 0 < n) (_hsq : Squarefree n) :
    (∀ (x y : ℚ) (h : Nonsingular (E n) x y), IsOfFinAddOrder (Point.some x y h) ↔
      y = 0 ∧ (x = 0 ∨ x = n ∨ x = -(n : ℚ))) ∧
    Nat.card (AddCommGroup.torsion (Point (E n))) = 4 ∧
      Nonempty (AddCommGroup.torsion (Point (E n)) ≃+ ZMod 2 × ZMod 2) := by
  have h : (n : ℚ) ≠ 0 := by positivity
  exact ⟨fun _ _ hh ↦ isOfFinAddOrder_some_congruentNumberCurve_iff h hh,
    rationalTorsion_congruentNumberCurve_structure n h⟩

end WeierstrassCurve.Affine
