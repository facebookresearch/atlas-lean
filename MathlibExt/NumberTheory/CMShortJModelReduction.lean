/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.Tactic

/-!
# The integral short model with prescribed nonexceptional j-invariant

The main theorem concerns one fixed equation, not necessarily a minimal equation of its
generic fiber.

## References

* Andrew Sutherland, MIT 18.783, Fall 2025, Lecture 21, §§21.1, 21.5.
-/

namespace WeierstrassCurve
open scoped NumberField

private abbrev model {R : Type*} [CommRing R] (j : R) : WeierstrassCurve R :=
  ⟨0,0,0,3*j*(1728-j),2*j*(1728-j)^2⟩

private lemma model_discr {R : Type*} [CommRing R] (j : R) :
    (model j).Δ = -(1728:R)^2*j^2*(1728-j)^3 := by
  simp only [Δ,b₂,b₄,b₆,b₈]; ring

/-- **The reduction locus of the short integral model with prescribed j-invariant.**
Let $K$ be a number field and $j\ne0,1728$ an element of its ring of integers $\mathcal O_K$.
Let $W$ be the curve $y^2=x^3+3j(1728-j)\,x+2j(1728-j)^2$ over $\mathcal O_K$. Its
discriminant is $-1728^2j^2(1728-j)^3$, and its base change to $K$ is an elliptic curve with
$j$-invariant $j$. For every ring homomorphism $\varphi$ from $\mathcal O_K$ to a field in which
$2\ne0$ and $3\ne0$, the curve obtained from $W$ along $\varphi$ is elliptic if and only if
$\varphi(j)\ne0$ and $\varphi(j)\ne1728$.

Source: Andrew Sutherland, [MIT 18.783, Lecture 21](https://math.mit.edu/classes/18.783/2025/LectureNotes21.pdf), Fall 2025, §21.1, p. 2 and §21.5, p. 9, gives the coefficients, the prescribed invariant and the discriminant test. The factored discriminant and exact exceptional residue classes are derived here. -/
public theorem cm_short_j_model_reduction_locus (K : Type*) [Field K] [NumberField K]
    (j : 𝓞 K) (h0 : j ≠ 0) (h1728 : j ≠ 1728) :
    let W : WeierstrassCurve (𝓞 K) := ⟨0,0,0,3*j*(1728-j),2*j*(1728-j)^2⟩
    let E := W.map (algebraMap (𝓞 K) K)
    W.Δ = -(1728:𝓞 K)^2*j^2*(1728-j)^3 ∧
      (∃ _ : E.IsElliptic, E.j=(j:K)) ∧
      ∀ (k : Type*) [Field k] (φ : 𝓞 K →+* k), (2:k)≠0 → (3:k)≠0 →
        ((W.map φ).IsElliptic ↔ φ j≠0 ∧ φ j≠1728) := by
  intro W E
  have eqn : W.Δ= -(1728:𝓞 K)^2*j^2*(1728-j)^3 := model_discr j
  have c : W.c₄= -144*j*(1728-j) := by simp only [W,c₄,b₂,b₄]; ring
  have d : W.Δ≠0 := by
    rw [eqn]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ h0))
      (pow_ne_zero _ (sub_ne_zero.mpr h1728.symm))
  have de : E.Δ≠0 := by
    rw [show E.Δ=algebraMap (𝓞 K) K W.Δ from W.map_Δ _]
    exact fun e => d (NumberField.RingOfIntegers.ext (by simpa using e))
  let hE := (isElliptic_iff E).mpr (isUnit_iff_ne_zero.mpr de)
  refine ⟨eqn,⟨hE,?_⟩,?_⟩
  · have H : W.c₄^3=j*W.Δ := by rw [c,eqn]; ring
    have H' := congrArg (algebraMap (𝓞 K) K) H
    rw [map_pow,map_mul,←W.map_c₄,←W.map_Δ] at H'
    rw [j_eq,show E.c₄^3=(j:K)*E.Δ from H']; field_simp
  · intro k _ φ h2 h3
    have hd : (1728:k)≠0 := by
      rw [show (1728:k)=2^6*3^3 by ring]; exact mul_ne_zero (pow_ne_zero _ h2) (pow_ne_zero _ h3)
    rw [isElliptic_iff,isUnit_iff_ne_zero,map_Δ,eqn]
    simp [map_ofNat,hd,sub_ne_zero,ne_comm (a := (1728:k))]

end WeierstrassCurve
