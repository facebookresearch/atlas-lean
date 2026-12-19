/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.VariableChange
public import Mathlib.FieldTheory.Finite.Basic
public import MathlibExt.AlgebraicGeometry.EllipticCurve.VariableChangeStabilizerShortNF
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Weierstrass changes of variables between short models

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 13, §13.2.
-/

namespace WeierstrassCurve
variable {K : Type*} [Field K]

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

/-- **Number of short-model automorphisms over a finite field.** Let $K$ be a field of $q$
elements with $2\ne0$ and $3\ne0$, and let $W:y^2=x^3+ax+b$ be an elliptic curve over $K$ in short
normal form. The group of variable changes over $K$ fixing $W$ has $\gcd(q-1,n)$ elements, where
$n=6$ if $j(W)=0$, $n=4$ if $j(W)=1728$, and $n=2$ otherwise
(`WeierstrassCurve.stabilizerRootIndex`).

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 13](https://math.mit.edu/classes/18.783/2025/LectureNotes13.pdf), Fall 2025, §13.2, Theorems 13.13–13.14, pp. 5–6. The counts are derived here using the cyclic multiplicative group of a finite field. -/
public theorem card_short_model_stabilizer [Finite K] (W : WeierstrassCurve K) [W.IsElliptic]
    [W.IsShortNF] (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0) :
    Nat.card (MulAction.stabilizer (VariableChange K) W) =
      (Nat.card K - 1).gcd (stabilizerRootIndex W) := by
  classical
  rw [Nat.card_congr (stabilizerMulEquivRootsOfUnity W h2 h3).toEquiv]
  have hk : rootsOfUnity (stabilizerRootIndex W) K =
      (powMonoidHom (stabilizerRootIndex W) : Kˣ →* Kˣ).ker := by
    ext u; rw [mem_rootsOfUnity, MonoidHom.mem_ker]; rfl
  rw [hk, IsCyclic.card_powMonoidHom_ker, Nat.card_units]

end WeierstrassCurve
