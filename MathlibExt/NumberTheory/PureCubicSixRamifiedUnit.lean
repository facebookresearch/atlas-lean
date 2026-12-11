/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Adjoin.Basic
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic

/-!
# The explicit unit and ramified cubic factors in the pure cubic field of six

The two cubes give the rational primes two and three up to inverse powers of one integral
unit. The two cubic minimal polynomials are certified by reduction modulo thirteen.

## References

* Keith Conrad, *The splitting field of X³ − 6 over Q*, pp. 1–3, Theorem 3,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/Qw6.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial

private noncomputable abbrev cub (R : Type*) [CommRing R] (a b c : ℤ) : R[X] :=
  X^3+C (a:R)*X^2+C (b:R)*X+C (c:R)
private lemma mon {R : Type*} [CommRing R] [Nontrivial R] (a b c : ℤ) : (cub R a b c).Monic := by
  dsimp [cub]; monicity!
private instance : Fact (Nat.Prime 13) := ⟨by decide⟩
private lemma irr (a b c : ℤ) (h : ∀ z : ZMod 13, z^3+a*z^2+b*z+c ≠ 0) :
    Irreducible (cub ℚ a b c) := by
  have hp : Irreducible (cub (ZMod 13) a b c) := irreducible_of_degree_le_three_of_not_isRoot
    (by have hd : (cub (ZMod 13) a b c).natDegree=3 := by dsimp [cub]; compute_degree!
        simp [hd]) (by intro z; simpa [IsRoot,cub] using h z)
  have hi : Irreducible (cub ℤ a b c) := Polynomial.Monic.irreducible_of_irreducible_map
    (Int.castRingHom (ZMod 13)) (cub ℤ a b c) (mon ..) (by simpa [cub] using hp)
  simpa [cub] using (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast
    (mon a b c : (cub ℤ a b c).Monic).isPrimitive).mp hi

/-- **The ramified factors of two and three in the pure cubic field of six.**
Let $\theta^3=6$ in a field containing $\mathbb Q$, and put $u=109+60\theta+33\theta^2$ and
$\pi=3+2\theta+\theta^2$. Then $u$ is a unit of $\mathbb Z[\theta]$, with inverse
$1-6\theta+3\theta^2$, and $2=(2-\theta)^3u$, $3=\pi^3u^{-1}$. The minimal polynomials of
$u$ and $\pi$ over $\mathbb Q$ are $X^3-327X^2+3X-1$ and $X^3-9X^2-9X-3$, respectively.

Source: Keith Conrad, *The splitting field of X³ − 6 over Q*, pp. 1–3, Theorem 3, clauses
on the factorizations and minimal polynomials,
<https://kconrad.math.uconn.edu/blurbs/gradnumthy/Qw6.pdf>.
The modular irreducibility certificates are derived here; no class number claim is made. -/
public theorem pure_cubic_six_ramified_unit {K : Type*} [Field K] [Algebra ℚ K]
    (θ : K) (hθ : θ ^ 3 = 6) :
    let u := 109+60*θ+33*θ^2; let v := 1-6*θ+3*θ^2; let π := 3+2*θ+θ^2
    u ∈ Algebra.adjoin ℤ {θ} ∧ v ∈ Algebra.adjoin ℤ {θ} ∧ u*v=1 ∧
      (2-θ)^3*u=2 ∧ π^3*v=3 ∧
      minpoly ℚ u = X^3-327*X^2+3*X-1 ∧ minpoly ℚ π = X^3-9*X^2-9*X-3 := by
  intro u v π
  have hmem : θ ∈ Algebra.adjoin ℤ ({θ}:Set K) := Algebra.subset_adjoin (by simp)
  have num (n : ℕ) : (n:K) ∈ Algebra.adjoin ℤ ({θ}:Set K) := Subalgebra.natCast_mem _ n
  have evalU : (cub ℚ (-327) 3 (-1)).aeval u = 0 := by
    simp [cub,u]; linear_combination ((35937)*θ^3 + (196020)*θ^2 + (356400)*θ^1 + (431622))*hθ
  have evalP : (cub ℚ (-9) (-9) (-3)).aeval π = 0 := by
    simp [cub,π]; linear_combination ((1)*θ^3 + (6)*θ^2 + (12)*θ^1 + (14))*hθ
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact add_mem (add_mem (num 109) (mul_mem (num 60) hmem)) (mul_mem (num 33) (pow_mem hmem 2))
  · exact add_mem (sub_mem (one_mem _) (mul_mem (num 6) hmem)) (mul_mem (num 3) (pow_mem hmem 2))
  · dsimp [u,v]; linear_combination ((99)*θ^1 + (-18))*hθ
  · dsimp [u]; linear_combination ((-33)*θ^2 + (138)*θ^1 + (-145))*hθ
  · dsimp [π,v]; linear_combination ((3)*θ^5 + (12)*θ^4 + (28)*θ^3 + (30)*θ^2 + (18)*θ^1 + (-4))*hθ
  · have H := minpoly.eq_of_irreducible_of_monic (irr (-327) 3 (-1) (by decide +kernel))
      evalU (mon ..)
    rw [← H]; simp [cub,map_ofNat,sub_eq_add_neg]
  · have H := minpoly.eq_of_irreducible_of_monic (irr (-9) (-9) (-3) (by decide +kernel))
      evalP (mon ..)
    rw [← H]; simp [cub,map_ofNat,sub_eq_add_neg]

end MathlibExt.NumberTheory
