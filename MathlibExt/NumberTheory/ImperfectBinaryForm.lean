/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.RatFunc.IntermediateField
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Tactic

/-!
# The binary form $X^p+aY^p$ over an imperfect field

## References

* J. S. Milne, *Elliptic Curves*, second edition, I, Example 1.2.
-/

namespace Polynomial

/-- **Over an imperfect field, $X^p+aY^p$ is irreducible but becomes the $p$th power of a line.**
Let $K$ be a field of characteristic $p$ and $a\in K$ not a $p$th power. Then the form
$X^p+aY^p$ is irreducible. Over any field $L$ of characteristic $p$ containing $K$ and an element
$u$ with $u^p=a$, the form equals $(X+uY)^p$, and the class of $X+uY$ in the quotient by the form
satisfies $(X+uY)^n=0$ exactly when $n\ge p$. We write the bivariate ring as $K[Y][X]$.

Source: J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf), I, Example 1.2, p. 6. The explicit nilpotence index in the quotient is derived here. -/
public theorem imperfect_binary_form_becomes_nonreduced {K L : Type*} [Field K] [Field L]
    (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra K L] [CharP L p] (a : K) (ha : ∀ c, c ^ p ≠ a)
    (u : L) (hu : u ^ p = algebraMap K L a) :
    let f : K[X][X] := X^p+C (C a*X^p)
    let g := f.map (Polynomial.mapRingHom (algebraMap K L))
    let l : L[X][X] := X+C (C u*X)
    Irreducible f ∧ g=l^p ∧ ∀ n : ℕ, (AdjoinRoot.mk g l)^n=0 ↔ p≤n := by
  classical
  intro f g l
  have hp := (Fact.out : p.Prime).pos
  have m : f.Monic := by
    change (X^p+C (C a*X^p)).Monic
    exact monic_X_pow_add_C (C a*X^p) hp.ne'
  have ir : Irreducible f := by
    apply (m.irreducible_iff_irreducible_map_fraction_map (K := RatFunc K)).mpr
    let y := (RatFunc.X : RatFunc K)
    have e : f.map (algebraMap K[X] (RatFunc K))=X^p-C (-(RatFunc.C a*y^p)) := by
      dsimp only [f,y]; rw [Polynomial.map_add,Polynomial.map_pow,map_X,map_C,map_mul,map_pow,
        RatFunc.algebraMap_C,RatFunc.algebraMap_X,map_neg,sub_neg_eq_add]
    rw [e]; apply irreducible_X_pow_sub_C_of_prime Fact.out; intro b hb
    let v := -b/y
    have h : v^p=RatFunc.C a := by
      rw [div_pow,show (-b)^p= -(b^p) from map_neg (frobenius _ p) b,hb,neg_neg];
      exact mul_div_cancel_right₀ _ (pow_ne_zero _ RatFunc.X_ne_zero)
    have hv : IsIntegral K v := ⟨X^p-C a,monic_X_pow_sub_C a hp.ne',by simp [h]⟩
    obtain ⟨s,es⟩ : ∃ s, v=RatFunc.C s := by
      by_contra n; exact v.transcendental_of_ne_C n hv.isAlgebraic
    apply ha s; apply RatFunc.C_injective; rw [map_pow,←es,h]
  have base : g=l^p := by
    dsimp only [g,f,l]; rw [Polynomial.map_add,Polynomial.map_pow,map_X,map_C]
    change X^p+C ((C a*X^p).map (algebraMap K L))=_
    rw [Polynomial.map_mul,map_C,Polynomial.map_pow,map_X,add_pow_char,←map_pow,mul_pow,←map_pow,hu]
  refine ⟨ir,base,?_⟩; intro n
  rw [←map_pow,AdjoinRoot.mk_eq_zero,base]; constructor
  · intro dvd
    have nd (i : ℕ) : (l^i).natDegree=i := by
      rw [natDegree_pow,show l.natDegree=1 by dsimp [l]; compute_degree!]; simp
    have nz : l≠0 := by intro e; have := nd 1; simp [e] at this
    simpa only [nd] using natDegree_le_of_dvd dvd (pow_ne_zero n nz)
  · exact pow_dvd_pow _

end Polynomial
