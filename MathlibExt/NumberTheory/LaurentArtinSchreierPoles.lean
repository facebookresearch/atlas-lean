/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.Tactic

/-!
# Pole orders in the additive Artin–Schreier quotient

A Laurent series with a pole of order $d$ has Artin–Schreier image with pole order $pd$.
Distinct monomials of negative degree prime to $p$ cannot therefore represent the same class.

## References

* Brian Conrad, Math 248A, *Some examples of extension fields*, §1, p. 1,
  <https://math.stanford.edu/~conrad/248APage/handouts/weirdfield.pdf>.
-/

namespace MathlibExt.NumberTheory

open HahnSeries

private lemma pole {k : Type*} [Field k] (p : ℕ) [hp : Fact p.Prime] (g : LaurentSeries k)
    (e : ℤ) (he : (g ^ p - g).orderTop = (e : WithTop ℤ)) (hn : e < 0) : (p:ℤ) ∣ e := by
  have nz : g ≠ 0 := by rintro rfl; simp [zero_pow hp.out.ne_zero] at he
  have E : (g^p).orderTop = ((p:ℤ)*g.order : ℤ) := by
    rw [← order_eq_orderTop_of_ne_zero (pow_ne_zero _ nz),order_pow]; simp
  have cmp := min_orderTop_le_orderTop_sub (x := g^p) (y := g)
  rw [E,← order_eq_orderTop_of_ne_zero nz,he,← WithTop.coe_min,WithTop.coe_le_coe] at cmp
  have pr : 1 < (p:ℤ) := by exact_mod_cast hp.out.one_lt
  have ng : g.order < 0 := by
    by_contra! h
    have := le_trans (le_min (mul_nonneg (zero_le_one.trans pr.le) h) h) cmp; omega
  have lt : (g^p).orderTop < g.orderTop := by
    rw [E,← order_eq_orderTop_of_ne_zero nz,WithTop.coe_lt_coe]
    nlinarith [mul_pos (sub_pos.mpr pr) (neg_pos.mpr ng)]
  rw [orderTop_sub lt,E,WithTop.coe_eq_coe] at he; exact ⟨g.order,he.symm⟩

/-- **Prime-to-characteristic poles distinguish infinitely many Artin–Schreier classes.**
Let $k$ be any field of characteristic $p>0$, and $K=k((t))$. In the additive quotient
$K/\{g^p-g:g\in K\}$ the classes of $t^{-n}$, for $n>0$ not divisible by $p$, are
pairwise distinct. In particular the quotient is infinite.

Source: Brian Conrad, Math 248A, *Some examples of extension fields*, §1, p. 1,
<https://math.stanford.edu/~conrad/248APage/handouts/weirdfield.pdf>. -/
public theorem laurent_artin_schreier_poles (k : Type*) [Field k] (p : ℕ) [hp : Fact p.Prime]
    [CharP k p] :
    let K := LaurentSeries k
    letI : CharP K p := charP_of_injective_ringHom (HahnSeries.C_injective (Γ := ℤ) (R := k)) p
    let AS := (frobenius K p).toAddMonoidHom - AddMonoidHom.id K
    let cls (n : ℕ) := QuotientAddGroup.mk' AS.range (single (-(n:ℤ)) (1:k))
    Function.Injective (fun i : {n : ℕ // 0 < n ∧ ¬p ∣ n} ↦ cls i.val) ∧
      Infinite (K ⧸ AS.range) := by
  intro K AS cls
  have different {n m : ℕ} (hmn : m<n) (h : ¬ p ∣ n) : cls n ≠ cls m := by
    intro H
    have Z := sub_eq_zero.mpr H
    rw [show cls n - cls m = QuotientAddGroup.mk' AS.range
      (single (-(n:ℤ)) (1:k) - single (-(m:ℤ)) (1:k)) from (map_sub ..).symm] at Z
    obtain ⟨g,hg⟩ := (QuotientAddGroup.eq_zero_iff _).mp Z
    change g^p-g=_ at hg
    have O : (g ^ p - g).orderTop = (-(n:ℤ) : ℤ) := by
      rw [hg,orderTop_sub (by
        rw [orderTop_single one_ne_zero,orderTop_single one_ne_zero,WithTop.coe_lt_coe]; omega),
        orderTop_single one_ne_zero]
    have D := pole p g _ O (by omega); exact h (by exact_mod_cast (dvd_neg.mp D))
  have inj : Function.Injective (fun i : {n : ℕ // 0<n ∧ ¬p∣n} ↦ cls i.val) := by
    intro i j E; apply Subtype.ext; rcases lt_trichotomy i.val j.val with h|h|h
    · exact False.elim (different h j.prop.2 E.symm)
    · exact h
    · exact False.elim (different h i.prop.2 E)
  refine ⟨inj,Infinite.of_injective (fun n : ℕ ↦ cls (p*n+1)) ?_⟩
  have nd (n : ℕ) : ¬p ∣ p*n+1 := by simp [Nat.dvd_add_right (dvd_mul_right p n),hp.out.ne_one]
  intro i j H; have E := inj (a₁ := ⟨p*i+1,by positivity,nd i⟩) (a₂ := ⟨p*j+1,by positivity,nd j⟩) H
  have e := congrArg Subtype.val E; simpa [hp.out.ne_zero] using e

end MathlibExt.NumberTheory
