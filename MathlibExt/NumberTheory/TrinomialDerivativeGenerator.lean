/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic

/-!
# The derivative value of an irreducible trinomial as a primitive element

## References

* J. S. Milne, *Fields and Galois Theory*, v5.10, Example 5.50.
-/

namespace IntermediateField
open Polynomial
open scoped IntermediateField

private lemma recover {E : Type*} [Field E] [CharZero E] {n : ℕ} (hn : 2 ≤ n) {a b x : E}
    (hb : b ≠ 0) (hx : x ^ n + a * x + b = 0) :
    let g := (n:E)*x^(n-1)+a
    let w := g+((n:E)-1)*a
    x*w= -(n:E)*b ∧ w≠0 ∧ w^n-(n:E)*a*w^(n-1)+(-1:E)^n*n^n*b^(n-1)=0 := by
  intro g w
  have en : n-1+1=n := by omega
  have hn' : (n:E) ≠ 0 := by exact_mod_cast (show n≠0 by omega)
  have h : x*w= -(n:E)*b := by
    have hx' : x^(n-1)*x+a*x+b=0 := by rwa [←pow_succ,en]
    dsimp [w,g]; linear_combination (n:E)*hx'
  have hw : w≠0 := by
    rintro hw; rw [hw,mul_zero] at h; exact (mul_ne_zero (neg_ne_zero.mpr hn') hb) h.symm
  refine ⟨h,hw,?_⟩
  suffices H : (w^n-(n:E)*a*w^(n-1)+(-1:E)^n*n^n*b^(n-1))*b=0 from
    (mul_eq_zero.mp H).resolve_right hb
  have hpow := congrArg (· ^ n) h
  rw [show -(n:E)*b=(-1:E)*(n:E)*b by ring] at hpow
  simp only [mul_pow] at hpow
  have hl : x*w^n = -(n:E)*b*w^(n-1) := by
    calc _ = (x*w)*w^(n-1) := by rw [mul_assoc,←pow_succ',en]
         _ = _ := by rw [h]
  have hbpow : b^(n-1)*b=b^n := by rw [←pow_succ,en]
  linear_combination (norm := ring1) w^n*hx - hpow - a*hl + (-1:E)^n*(n:E)^n*hbpow

/-- **The minimal polynomial of the derivative at a root of a trinomial.**
Let $F$ have characteristic zero and let $f=X^n+aX+b$ be irreducible over $F$, with $n\ge2$
and $b\ne0$. If $\alpha$ is a root in a field extension and $\gamma=f'(\alpha)$, then
$F(\alpha)=F(\gamma)$. With $W=Y+(n-1)a$, the monic minimal polynomial of $\gamma$ is
$W^n-naW^{n-1}+(-1)^n n^n b^{n-1}$, regarded as a polynomial in $Y$ over $F$.

Source: J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (2022), Example 5.50, p. 85, gives the generator recovery and the displayed minimal polynomial. Here the base field has characteristic zero and the constant term is nonzero. -/
public theorem trinomial_derivative_generator_minpoly {F E : Type*} [Field F] [CharZero F]
    [Field E] [Algebra F E] {n : ℕ} (hn : 2 ≤ n) (a b : F) (hb : b ≠ 0)
    (hirr : Irreducible (X ^ n + C a * X + C b)) (α : E)
    (hα : aeval α (X ^ n + C a * X + C b) = 0) :
    let f := X ^ n + C a * X + C b
    let γ := aeval α f.derivative
    let W := X + C (((n : F)-1)*a)
    F⟮α⟯ = F⟮γ⟯ ∧ minpoly F γ = W ^ n - C ((n:F)*a) * W ^ (n-1) +
      C ((-1:F)^n*(n:F)^n*b^(n-1)) := by
  intro f γ W; let := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective F E)
  have nz : n ≠ 0 := by omega
  have no : n ≠ 1 := by omega
  have nl : 1 ≤ n := by omega
  have nh : ¬n ≤ 1 := by omega
  have nd : n ≠ n-1 := by omega
  let φ := algebraMap F E
  have hfn : f.natDegree = n := by dsimp [f]; compute_degree!; simp_all
  have hfm : f.Monic := by dsimp [f]; monicity!; simp_all
  have mα : f=minpoly F α := minpoly.eq_of_irreducible_of_monic hirr hα hfm
  have intα : IsIntegral F α := ⟨f,hfm,hα⟩
  have hγ : γ=(n:E)*α^(n-1)+φ a := by simp [γ,f,φ,derivative_X_pow]
  have hx : α^n+φ a*α+φ b=0 := by simpa [φ] using hα
  obtain ⟨eqn,hw,ann⟩ := recover hn ((_root_.map_ne_zero φ).mpr hb) hx
  rw [←hγ] at eqn hw ann
  have mf (c : F) : φ c ∈ F⟮γ⟯ := algebraMap_mem _ _
  have hnmem : (n:E) ∈ F⟮γ⟯ := by exact_mod_cast (F⟮γ⟯.natCast_mem n)
  have eqF : F⟮α⟯ = F⟮γ⟯ := by
    apply le_antisymm <;> apply adjoin_simple_le_iff.mpr
    · rw [(eq_div_iff hw).mpr eqn]; exact F⟮γ⟯.div_mem (F⟮γ⟯.mul_mem (F⟮γ⟯.neg_mem hnmem) (mf b))
        (F⟮γ⟯.add_mem (mem_adjoin_simple_self F γ)
          (F⟮γ⟯.mul_mem (F⟮γ⟯.sub_mem hnmem F⟮γ⟯.one_mem) (mf a)))
    · rw [hγ]; exact F⟮α⟯.add_mem (F⟮α⟯.mul_mem (F⟮α⟯.natCast_mem n)
        (F⟮α⟯.toSubalgebra.pow_mem (mem_adjoin_simple_self F α) (n-1))) (algebraMap_mem _ _)
  let P := W^n-C ((n:F)*a)*W^(n-1)+C ((-1:F)^n*(n:F)^n*b^(n-1))
  have hdeg : P.natDegree=n := by dsimp [P,W]; compute_degree!; simp_all
  have hmon : P.Monic := by dsimp [P,W]; monicity!; simp_all
  have hzero : aeval γ P=0 := by simpa [P,W,φ] using ann
  have intγ : IsIntegral F γ := ⟨P,hmon,hzero⟩
  have dγ : (minpoly F γ).natDegree=n := by
    rw [← adjoin.finrank intγ,←eqF,adjoin.finrank intα,←mα,hfn]
  refine ⟨eqF,?_⟩; exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic intγ) hmon
    (minpoly.dvd F γ hzero) (by rw [hdeg,dγ])).symm

end IntermediateField
