/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Ring

/-!
# Weierstrass changes of variables between short models

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 13, §13.2.
-/

namespace WeierstrassCurve
variable {K : Type*} [Field K]
private abbrev W (a b : K) : WeierstrassCurve K := ⟨0,0,0,a,b⟩

/-- **Admissible changes between short models.**
Let $K$ be a field of characteristic different from two and three, and let $a,b,c,d\in K$.
An admissible Weierstrass change $(u,r,s,t)$ with $u\in K^\times$ and $r,s,t\in K$ sends
$y^2=x^3+ax+b$ to $y^2=x^3+cx+d$ exactly when $r=s=t=0$, $c=u^{-4}a$, and $d=u^{-6}b$.
The inverse powers use the convention of substituting old coordinates in terms of new ones.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 13](https://math.mit.edu/classes/18.783/2025/LectureNotes13.pdf), Fall 2025, §13.2, Theorem 13.13, p. 5. The coefficient comparison for an arbitrary admissible change, including singular short models, is derived here. -/
public theorem short_change_iff (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (a b c d : K) (V : VariableChange K) :
    V • (⟨0, 0, 0, a, b⟩ : WeierstrassCurve K) = ⟨0, 0, 0, c, d⟩ ↔
      V.r = 0 ∧ V.s = 0 ∧ V.t = 0 ∧ (↑V.u⁻¹ : K) ^ 4 * a = c ∧ (↑V.u⁻¹ : K) ^ 6 * b = d := by
  constructor
  · intro h
    have h₁ := congrArg WeierstrassCurve.a₁ h
    have h₂ := congrArg WeierstrassCurve.a₂ h
    have h₃ := congrArg WeierstrassCurve.a₃ h
    have h₄ := congrArg WeierstrassCurve.a₄ h
    have h₆ := congrArg WeierstrassCurve.a₆ h
    simp only [variableChange_a₁, zero_add, mul_eq_zero, Units.ne_zero, false_or, h2] at h₁
    have hr : V.r = 0 := by simpa [variableChange_a₂, h₁, h3] using h₂
    have ht : V.t = 0 := by simpa [variableChange_a₃, h2] using h₃
    exact ⟨hr,h₁,ht,by simpa [variableChange_a₄,h₁,hr,ht] using h₄,
      by simpa [variableChange_a₆,h₁,hr,ht] using h₆⟩
  · rintro ⟨hr,hs,ht,ha,hb⟩
    simp only [Units.val_inv_eq_inv_val, inv_pow] at ha hb
    ext <;> simp [variableChange_def,hr,hs,ht,ha,hb]

private lemma scalings (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) (a b : K) :
    Nat.card {V : VariableChange K // V • W a b = W a b} =
    Nat.card {u : Kˣ // (u : K)^4*a = a ∧ (u : K)^6*b = b} := by
  apply Nat.card_congr
  exact {
    toFun := fun V => ⟨V.val.u⁻¹, ((short_change_iff h2 h3 ..).mp V.2).2.2.2⟩
    invFun := fun u => ⟨⟨u.val⁻¹,0,0,0⟩, (short_change_iff h2 h3 ..).mpr
      ⟨rfl,rfl,rfl,by simpa using u.2.1,by simpa using u.2.2⟩⟩
    left_inv := by rintro ⟨⟨u,r,s,t⟩,h⟩; obtain ⟨hr,hs,ht,-⟩ := (short_change_iff h2 h3 ..).mp h
                   apply Subtype.ext; simp_all
    right_inv := by intro u; apply Subtype.ext; simp }

open scoped Classical in /-- **Number of short-model automorphisms over a finite field.** Let $K$ be
a field of $q$ elements of characteristic other than two and three. For $E:y^2=x^3+ax+b$ over $K$
with $4a^3+27b^2\ne0$, count the admissible Weierstrass changes over $K$ preserving its equation. If
$a=0$ the count is $\gcd(6,q-1)$; if $b=0$ it is $\gcd(4,q-1)$; if $a,b\ne0$ it is two. The first
two cases correspond to $j(E)=0$ and $1728$, respectively.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 13](https://math.mit.edu/classes/18.783/2025/LectureNotes13.pdf), Fall 2025, §13.2, Theorems 13.13–13.14, pp. 5–6. The counts are derived here using the cyclic multiplicative group of a finite field. -/
public theorem card_short_model_stabilizer [Finite K] (h2 : ringChar K ≠ 2) (h3 : (3 : K) ≠ 0)
    (a b : K) (hΔ : 4 * a ^ 3 + 27 * b ^ 2 ≠ 0) :
    Nat.card {V : VariableChange K // V • (⟨0, 0, 0, a, b⟩ : WeierstrassCurve K) =
      ⟨0, 0, 0, a, b⟩} = if a = 0 then (Nat.card K - 1).gcd 6
        else if b = 0 then (Nat.card K - 1).gcd 4 else 2 := by
  classical
  let := Fintype.ofFinite K
  rw [scalings (Ring.two_ne_zero h2) h3]
  have cnt (m : ℕ) : Nat.card {u : Kˣ // (u : K)^m = 1} = (Nat.card K - 1).gcd m := by
    calc _ = Nat.card (powMonoidHom m : Kˣ →* Kˣ).ker := Nat.card_congr
           (Equiv.subtypeEquivRight fun u => by
             rw [MonoidHom.mem_ker]; change _ ↔ u^m = 1; rw [← Units.val_inj]; rfl)
         _ = _ := by rw [IsCyclic.card_powMonoidHom_ker, Nat.card_units]
  have eq (z w : K) (hw : w ≠ 0) : z*w=w ↔ z=1 := by rw [← mul_eq_left₀ hw, mul_comm z w]
  by_cases ha : a = 0
  · subst a; have hb : b ≠ 0 := by intro e; simp [e] at hΔ
    simpa [hb, eq _ _ hb] using cnt 6
  by_cases hb : b = 0
  · subst b; simpa [ha, eq _ _ ha] using cnt 4
  rw [ite_eq_right ha, ite_eq_right hb]
  have equiv (u : Kˣ) : (u : K)^4*a = a ∧ (u : K)^6*b = b ↔ (u : K)^2 = 1 := by
    rw [eq _ _ ha, eq _ _ hb]; constructor
    · rintro ⟨h4,h6⟩; rwa [show (u : K)^6 = (u : K)^4*(u : K)^2 by ring,h4,one_mul] at h6
    · intro hh; constructor
      · rw [show (u : K)^4 = ((u : K)^2)^2 by ring, hh, one_pow]
      · rw [show (u : K)^6 = ((u : K)^2)^3 by ring, hh, one_pow]
  rw [Nat.card_congr (Equiv.subtypeEquivRight equiv), cnt, Nat.gcd_eq_right]
  have H := FiniteField.odd_card_of_char_ne_two h2
  rw [Nat.card_eq_fintype_card]; omega

end WeierstrassCurve
