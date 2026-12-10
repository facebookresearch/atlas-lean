/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.JacobiTwoSquareCount
import Mathlib.Tactic.FinCases

/-!
# Remove signs and order from two-square representation counts

## References

* Eric W. Weisstein, [*Pythagorean Triple*](https://mathworld.wolfram.com/PythagoreanTriple.html), MathWorld, equations (30)–(32); Keith Conrad, [*Sums of two squares and lattices*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Picksumofsq.pdf), Theorem 1 and display (1), p. 1.
-/

namespace SumSquares

private abbrev Full (n : ℕ) := {z : ℤ × ℤ // z.1 ^ 2 + z.2 ^ 2 = n}
private abbrev Q (n : ℕ) := {z : ℕ × ℕ // 0 < z.1 ∧ z.1 ^ 2 + z.2 ^ 2 = n}
private abbrev U (n : ℕ) := {z : ℕ × ℕ // z.1 ≤ z.2 ∧ z.1 ^ 2 + z.2 ^ 2 = n}
private abbrev S (n : ℕ) := {z : ℕ × ℕ // 0 < z.1 ∧ z.1 < z.2 ∧ z.1 ^ 2 + z.2 ^ 2 = n}
private abbrev B (k n : ℕ) := {a : ℕ // k * a ^ 2 = n}

private instance (n : ℕ) : Finite (U n) := Finite.of_injective
  (fun z : U n ↦ (⟨(z.val.1, z.val.2), by dsimp only; exact_mod_cast z.prop.2⟩ : Full n))
  (fun a b h ↦ by
    have hx : (a.val.1 : ℤ) = b.val.1 := congrArg (fun z : Full n ↦ z.val.1) h
    have hy : (a.val.2 : ℤ) = b.val.2 := congrArg (fun z : Full n ↦ z.val.2) h
    exact Subtype.ext (Prod.ext (by exact_mod_cast hx) (by exact_mod_cast hy)))

private instance (n : ℕ) : Finite (S n) := Finite.of_injective
  (fun z : S n ↦ (⟨z.val,z.prop.2.1.le,z.prop.2.2⟩ : U n))
  (fun _ _ h ↦ Subtype.ext (congrArg (fun z : U n ↦ z.val) h))

private instance (k n : ℕ) [NeZero k] : Subsingleton (B k n) := ⟨fun x y ↦ by
  have h := Nat.mul_left_cancel (Nat.pos_of_ne_zero (NeZero.ne k)) (x.prop.trans y.prop.symm)
  exact Subtype.ext (by nlinarith [sq_nonneg ((x.val : ℤ) - y.val)])⟩

private def turn (j : Fin 4) (x y : ℤ) : ℤ × ℤ :=
  if j = 0 then (x,y) else if j = 1 then (-y,x) else if j = 2 then (-x,-y) else (y,-x)

private lemma quadrants {n : ℕ} (hn : 0 < n) : Nat.card (Full n) = 4 * Nat.card (Q n) := by
  let f (p : Fin 4 × Q n) : Full n := ⟨turn p.1 p.2.val.1 p.2.val.2, by
    have h : (p.2.val.1 : ℤ)^2 + (p.2.val.2 : ℤ)^2 = n := by exact_mod_cast p.2.prop.2
    dsimp only [turn]; split_ifs <;> dsimp <;> linarith only [h]⟩
  have H : Function.Bijective f := by
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩ h
      have hx := congrArg (fun p : Full n ↦ p.val.1) h
      have hy := congrArg (fun p : Full n ↦ p.val.2) h
      have ha := a.prop.1; have hb := b.prop.1
      fin_cases i <;> fin_cases j <;> norm_num [f, turn] at hx hy ⊢
      all_goals first | exact Subtype.ext (Prod.ext (by omega) (by omega)) | omega
    · rintro ⟨⟨x,y⟩,he⟩
      change x^2 + y^2 = (n : ℤ) at he
      have make (a b : ℤ) (ha : 0 < a) (hb : 0 ≤ b) (h : a^2 + b^2 = n) :
          ∃ z : Q n, (z.val.1 : ℤ) = a ∧ (z.val.2 : ℤ) = b := by
        refine ⟨⟨(a.toNat, b.toNat), by omega, ?_⟩,
          Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hb⟩
        dsimp; zify; simpa [Int.toNat_of_nonneg ha.le, Int.toNat_of_nonneg hb] using h
      rcases lt_trichotomy x 0 with hx | rfl | hx
      · by_cases hy : 0 < y
        · obtain ⟨z,ha,hb⟩ := make y (-x) hy (by omega) (by nlinarith)
          exact ⟨(1,z), Subtype.ext (by simp [f, turn, ha, hb])⟩
        · obtain ⟨z,ha,hb⟩ := make (-x) (-y) (by omega) (by omega) (by nlinarith)
          exact ⟨(2,z), Subtype.ext (by simp [f, turn, ha, hb])⟩
      · by_cases hy : 0 < y
        · obtain ⟨z,ha,hb⟩ := make y 0 hy (by decide) (by nlinarith)
          exact ⟨(1,z), Subtype.ext (by simp [f, turn, ha, hb])⟩
        · have hy' : y ≠ 0 := by rintro rfl; norm_num at he; omega
          obtain ⟨z,ha,hb⟩ := make (-y) 0 (by omega) (by decide) (by nlinarith)
          exact ⟨(3,z), Subtype.ext (by simp [f, turn, ha, hb])⟩
      · by_cases hy : 0 ≤ y
        · obtain ⟨z,ha,hb⟩ := make x y hx hy he
          exact ⟨(0,z), Subtype.ext (by simp [f, turn, ha, hb])⟩
        · obtain ⟨z,ha,hb⟩ := make (-y) x (by omega) hx.le (by nlinarith)
          exact ⟨(3,z), Subtype.ext (by simp [f, turn, ha, hb])⟩
  rw [← Nat.card_congr (Equiv.ofBijective f H), Nat.card_prod, Nat.card_fin]

private lemma sort_chamber {n : ℕ} (hn : 0 < n) :
    Nat.card (Q n) = Nat.card (U n) + Nat.card (S n) := by
  let e : Q n ≃ U n ⊕ S n :=
    { toFun := fun z ↦ if h : z.val.2 ≤ z.val.1 then
          .inl ⟨(z.val.2,z.val.1), h, (add_comm ..).trans z.prop.2⟩
        else .inr ⟨z.val,z.prop.1,lt_of_not_ge h,z.prop.2⟩
      invFun := fun z ↦ match z with
        | .inl u => ⟨(u.val.2,u.val.1), by
            have := u.prop.1; have := u.prop.2; by_contra! H
            have h₁ : u.val.1 = 0 := by omega
            have h₂ : u.val.2 = 0 := by omega
            simp_all, (add_comm ..).trans u.prop.2⟩
        | .inr s => ⟨s.val,s.prop.1,s.prop.2.2⟩
      left_inv := fun z ↦ by by_cases h : z.val.2 ≤ z.val.1 <;> simp [h]
      right_inv := by
        rintro (u | s)
        · simp [u.prop.1]
        · simp [s.prop.2.1.not_ge] }
  rw [Nat.card_congr e, Nat.card_sum]

private lemma boundary {n : ℕ} (hn : 0 < n) :
    Nat.card (U n) = Nat.card (S n) + Nat.card (B 1 n) + Nat.card (B 2 n) := by
  let e : U n ≃ (S n ⊕ B 1 n) ⊕ B 2 n :=
    { toFun := fun z ↦ if h : z.val.1 = z.val.2 then .inr ⟨z.val.2, by
          have H := z.prop.2; rw [h] at H; omega⟩
        else if h₀ : z.val.1 = 0 then .inl (.inr ⟨z.val.2, by simpa [h₀] using z.prop.2⟩)
        else .inl (.inl ⟨z.val,Nat.pos_of_ne_zero h₀,lt_of_le_of_ne z.prop.1 h,z.prop.2⟩)
      invFun := fun u ↦ match u with
        | .inl (.inl s) => ⟨s.val,s.prop.2.1.le,s.prop.2.2⟩
        | .inl (.inr a) => ⟨(0,a.val), Nat.zero_le _, by simpa using a.prop⟩
        | .inr d => ⟨(d.val,d.val), le_rfl, by simpa [two_mul] using d.prop⟩
      left_inv := fun z ↦ by dsimp; split_ifs <;> apply Subtype.ext <;> apply Prod.ext <;> simp_all
      right_inv := by
        rintro ((s | a) | d)
        · simp [s.prop.2.1.ne, s.prop.1.ne']
        · have ha : a.val ≠ 0 := by intro H; have := a.prop; simp [H] at this; omega
          simp [Ne.symm ha]
        · simp }
  rw [Nat.card_congr e, Nat.card_sum, Nat.card_sum]

open Classical in
private lemma boundary_card (k n : ℕ) [NeZero k] : Nat.card (B k n) =
    if ∃ a : ℕ, k * a^2 = n then 1 else 0 := by
  split_ifs with h
  · obtain ⟨a,ha⟩ := h; have : Nonempty (B k n) := ⟨⟨a,ha⟩⟩
    exact Nat.card_eq_one_iff_unique.mpr ⟨inferInstance, this⟩
  · have : IsEmpty (B k n) := ⟨fun a ↦ h ⟨a.val,a.prop⟩⟩; exact Nat.card_of_isEmpty

open Classical in
/-- **Unordered two-square representations.** For an integer $n \ge 1$, let $u(n)$ be the number
of pairs of integers $(a, b)$ with $0 \le a \le b$ and $a^2 + b^2 = n$, and let $r_2(n)$ be the
number of pairs $(x, y) \in \mathbb{Z}^2$ with $x^2 + y^2 = n$, counted with order and signs. Then
$8u(n) = r_2(n) + 4[\,n = s^2\,] + 4[\,n = 2s^2\,]$, where $[\,n = s^2\,]$ is $1$ if $n$ is the
square of an integer and $0$ otherwise, and $[\,n = 2s^2\,]$ is $1$ if $n$ is twice the square of
an integer and $0$ otherwise.

Source: K. Conrad, [*Sums of two squares and
lattices*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Picksumofsq.pdf), Theorem 1 and display
(1), p. 1 (states that if an odd prime $p$ equals $a^2 + b^2$, then the integer solutions of
$x^2 + y^2 = p$ are exactly the eight points $(\pm a, \pm b)$ and $(\pm b, \pm a)$); the source does
not state the formula for general $n$. -/
public theorem eight_mul_unordered_two_square_count {n : ℕ} (hn : 0 < n) :
    8 * Nat.card {z : ℕ × ℕ // z.1 ≤ z.2 ∧ z.1 ^ 2 + z.2 ^ 2 = n} =
      representationNumber 2 n + 4 * (if ∃ a : ℕ, a ^ 2 = n then 1 else 0) +
        4 * (if ∃ a : ℕ, 2 * a ^ 2 = n then 1 else 0) := by
  have h := quadrants hn; have h' := sort_chamber hn; have h'' := boundary hn
  have hA := boundary_card 1 n; simp only [one_mul] at hA
  have hD := boundary_card 2 n
  change 8 * Nat.card (U n) = _
  rw [representationNumber_two_eq, Fintype.card_eq_nat_card]
  change 8 * Nat.card (U n) = Nat.card (Full n) +
    4 * (if ∃ a : ℕ, a ^ 2 = n then 1 else 0) + 4 * (if ∃ a : ℕ, 2 * a ^ 2 = n then 1 else 0)
  omega

/-- **Pythagorean triangles with given hypotenuse.** For an integer $c \ge 1$, let $t(c)$ be the
number of pairs of integers $(a, b)$ with $0 < a < b$ and $a^2 + b^2 = c^2$, primitive and
imprimitive triangles both counted, and let $r_2(c^2)$ be the number of pairs
$(x, y) \in \mathbb{Z}^2$ with $x^2 + y^2 = c^2$, counted with order and signs. Then
$t(c) = \lfloor \max(r_2(c^2) - 4, 0)/8 \rfloor$.

Source: E. W. Weisstein, [*Pythagorean Triple*](https://mathworld.wolfram.com/PythagoreanTriple.html),
MathWorld, equations (30)–(32); the expression through $r_2(c^2)$ is derived here. -/
public theorem card_triangles_with_hypotenuse {c : ℕ} (hc : 0 < c) :
    Nat.card {z : ℕ × ℕ // 0 < z.1 ∧ z.1 < z.2 ∧ z.1 ^ 2 + z.2 ^ 2 = c ^ 2} =
      (representationNumber 2 (c ^ 2) - 4) / 8 := by
  classical
  have hpos := pow_pos hc 2
  have h := quadrants hpos; have h' := sort_chamber hpos; have h'' := boundary hpos
  have hA : Nat.card (B 1 (c^2)) = 1 := by rw [boundary_card, ite_eq_left ⟨c, by simp⟩]
  have hD : Nat.card (B 2 (c^2)) = 0 := by
    rw [boundary_card, ite_eq_right]; rintro ⟨a,ha⟩
    have ha₀ : a ≠ 0 := by rintro rfl; simp at ha; omega
    have H := congrArg (fun z : ℕ ↦ z.factorization 2) ha
    rw [Nat.factorization_mul (by decide) (pow_ne_zero _ ha₀), Nat.factorization_pow,
      Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
      Nat.Prime.factorization_self Nat.prime_two] at H
    simp only [nsmul_eq_mul] at H; omega
  rw [representationNumber_two_eq, Fintype.card_eq_nat_card]
  change Nat.card (S (c^2)) = (Nat.card (Full (c^2)) - 4) / 8
  omega

end SumSquares
