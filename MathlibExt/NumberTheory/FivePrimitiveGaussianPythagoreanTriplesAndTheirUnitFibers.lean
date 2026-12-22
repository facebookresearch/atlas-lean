/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.GaussianIntPrimeBasics
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Five primitive Pythagorean triples over the Gaussian integers -/

namespace MetaMathlibExt
open GaussianInt
private abbrev R := GaussianInt
private def triple (u z w : R) := (u*(z^2-w^2),2*u*z*w,u*(z^2+w^2))
private lemma fibers (z w : R) (nz : z ≠ 0) (cop : IsCoprime z w) (v Z W : R) :
    triple v Z W=triple 1 z w ↔ ∃! j : Fin 4,
      v=(unitVal j)^2 ∧ Z=unitVal j*z ∧ W=unitVal j*w := by
  have fourth (j : Fin 4) : unitVal j ^ 4=1 := (by decide : ∀ j : Fin 4, unitVal j ^ 4=1) j
  constructor
  · intro H; have A0 := Prod.mk.inj H
    obtain ⟨a,bc⟩ := A0; obtain ⟨b,c⟩ := Prod.mk.inj bc
    change v*(Z^2-W^2)=1*(z^2-w^2) at a
    change 2*v*Z*W=2*1*z*w at b; change v*(Z^2+W^2)=1*(z^2+w^2) at c
    have A : v*Z^2=z^2 := mul_left_cancel₀ (by decide : (2:R)≠0) (by linear_combination a+c)
    have B : v*Z*W=z*w := mul_left_cancel₀ (by decide : (2:R)≠0) (by linear_combination b)
    have non : v*Z≠0 := by
      intro e; rw [pow_two,← mul_assoc,e,zero_mul] at A; exact pow_ne_zero 2 nz A.symm
    have cross : Z*w=z*W := mul_left_cancel₀ non (by linear_combination w*A-z*B)
    obtain ⟨e,E⟩ := cop.dvd_of_dvd_mul_right (show z∣Z*w from ⟨W,cross⟩)
    have F : W=e*w := mul_left_cancel₀ nz (by rw [← cross,E]; ring)
    have V : v*e^2=1 := mul_right_cancel₀ (pow_ne_zero 2 nz) (by rw [E] at A; linear_combination A)
    have eu : IsUnit e := IsUnit.of_mul_eq_one (v*e) (by linear_combination V)
    obtain ⟨j,rfl⟩ := unitVal_complete e eu
    have e0 : unitVal j≠0 := eu.ne_zero
    have J : v=(unitVal j)^2 := mul_right_cancel₀ (pow_ne_zero 2 e0) (by
      rw [V,← pow_add]; exact (fourth j).symm)
    refine ⟨j,⟨J,by rw [E,mul_comm],F⟩,?_⟩
    intro k H; apply unitVal_inj; apply mul_right_cancel₀ nz
    rw [← H.2.1,E,mul_comm]
  · rintro ⟨j,⟨rfl,rfl,rfl⟩,_⟩; unfold triple; apply Prod.ext
    · dsimp only; linear_combination (z^2-w^2)*(fourth j)
    · apply Prod.ext <;> dsimp only
      · linear_combination (2*z*w)*(fourth j)
      · linear_combination (z^2+w^2)*(fourth j)
private def z : Fin 5 → R := ![⟨1,1⟩,⟨2,1⟩,⟨2,-1⟩,⟨3,1⟩,⟨4,1⟩]
private def w : Fin 5 → R := ![⟨1,0⟩,⟨1,1⟩,⟨1,1⟩,⟨3,0⟩,⟨2,0⟩]
private def a : Fin 5 → R := ![⟨-1,2⟩,⟨3,2⟩,⟨3,-6⟩,⟨-1,6⟩,⟨11,8⟩]
private def b : Fin 5 → R := ![⟨2,2⟩,⟨2,6⟩,⟨6,2⟩,⟨18,6⟩,⟨16,4⟩]
private def c : Fin 5 → R := ![⟨1,2⟩,⟨3,6⟩,⟨3,-2⟩,⟨17,6⟩,⟨19,8⟩]
private def ord : Fin 5 → ℕ := ![3,3,3,3,4]
private lemma copzw (j : Fin 5) : IsCoprime (z j) (w j) := by
  let u : Fin 5 → R := ![⟨0,0⟩,⟨0,1⟩,⟨0,-1⟩,⟨0,-1⟩,⟨0,-1⟩]
  let v : Fin 5 → R := ![⟨1,0⟩,⟨0,-2⟩,⟨2,0⟩,⟨0,1⟩,⟨0,2⟩]
  exact ⟨u j,v j,(show ∀ j, u j*z j+v j*w j=1 by decide +kernel) j⟩
private lemma copab (j : Fin 5) : IsCoprime (a j) (b j) := by
  let u : Fin 5 → R := ![⟨1,0⟩,⟨3,2⟩,⟨1,0⟩,⟨-1,6⟩,⟨3,4⟩]
  let v : Fin 5 → R := ![⟨0,-1⟩,⟨-2,0⟩,⟨0,1⟩,⟨2,0⟩,⟨-1,-4⟩]
  exact ⟨u j,v j,(show ∀ j, u j*a j+v j*b j=1 by decide +kernel) j⟩
private lemma copac (j : Fin 5) : IsCoprime (a j) (c j) := by
  let u : Fin 5 → R := ![⟨0,1⟩,⟨-3,-2⟩,⟨2,0⟩,⟨1,-6⟩,⟨7,3⟩]
  let v : Fin 5 → R := ![⟨1,-1⟩,⟨2,0⟩,⟨-3,2⟩,⟨-2,0⟩,⟨-4,-3⟩]
  exact ⟨u j,v j,(show ∀ j, u j*a j+v j*c j=1 by decide +kernel) j⟩
private lemma copbc (j : Fin 5) : IsCoprime (b j) (c j) := by
  let u : Fin 5 → R := ![⟨1,0⟩,⟨-1,0⟩,⟨0,2⟩,⟨1,0⟩,⟨7,-4⟩]
  let v : Fin 5 → R := ![⟨-1,0⟩,⟨1,0⟩,⟨3,-2⟩,⟨-1,0⟩,⟨-5,4⟩]
  exact ⟨u j,v j,(show ∀ j, u j*b j+v j*c j=1 by decide +kernel) j⟩
private lemma divs (j : Fin 5) : let p : R := ⟨1,1⟩
    p^(ord j)∣b j ∧ ¬p^(ord j+1)∣b j := by
  let p : R := ⟨1,1⟩
  let q : Fin 5 → R := ![⟨0,-1⟩,⟨1,-2⟩,⟨-1,-2⟩,⟨-3,-6⟩,⟨-4,-1⟩]
  refine ⟨⟨q j,(show ∀ j, b j=p^(ord j)*q j by decide +kernel) j⟩,?_⟩
  intro H; obtain ⟨x,X⟩ := H
  have Q := (show ∀ j, b j=p^(ord j)*q j by decide +kernel) j
  rw [Q,pow_succ,mul_assoc] at X
  have e : q j=p*x := mul_left_cancel₀ (pow_ne_zero _ (by decide : p≠0)) X
  have A := congrArg Zsqrtd.re e; have B := congrArg Zsqrtd.im e
  change (q j).re=1*x.re+(-1)*1*x.im at A; change (q j).im=1*x.im+1*x.re at B
  fin_cases j <;> norm_num [q] at A B <;> omega

/-- **Five Gaussian Pythagorean triples have four parameter choices apiece.**
The triples $(\alpha,\beta,\gamma)$ are $(-1+2i,2+2i,1+2i)$, $(3+2i,2+6i,3+6i)$, $(3-6i,6+2i,3-2i)$,
$(-1+6i,18+6i,17+6i)$ and $(11+8i,16+4i,19+8i)$, given with $u=1$ by $(z,w)=(1+i,1)$, $(2+i,1+i)$,
$(2-i,1+i)$, $(3+i,3)$ and $(4+i,2)$. Each satisfies $\alpha^2+\beta^2=\gamma^2$ and is primitive:
its entries are pairwise coprime in $\mathbb Z[i]$. For arbitrary Gaussian integers $v,Z,W$, the
ordered output $(v(Z^2-W^2),2vZW,v(Z^2+W^2))$ equals the corresponding triple iff
$(v,Z,W)=(\varepsilon^2,\varepsilon z,\varepsilon w)$ for a unique $\varepsilon\in\{1,-1,i,-i\}$.
The exact orders of the middle coordinates at $1+i$ are $3,3,3,3,4$ respectively.

Source: K. Conrad, [*The Gaussian integers*](https://kconrad.math.uconn.edu/blurbs/ugradnumthy/Zinotes.pdf),
Appendix B, Theorem B.1, pp. 35–37 and table on p. 37. Theorem B.1 compares admissible
parameters; ruling out all other inputs, and the orders, are derived here. -/
public theorem five_primitive_gaussian_pythagorean_triples_and_their_unit_fibers :
    let z : Fin 5 → GaussianInt := ![⟨1,1⟩,⟨2,1⟩,⟨2,-1⟩,⟨3,1⟩,⟨4,1⟩]
    let w : Fin 5 → GaussianInt := ![⟨1,0⟩,⟨1,1⟩,⟨1,1⟩,⟨3,0⟩,⟨2,0⟩]
    let a : Fin 5 → GaussianInt := ![⟨-1,2⟩,⟨3,2⟩,⟨3,-6⟩,⟨-1,6⟩,⟨11,8⟩]
    let b : Fin 5 → GaussianInt := ![⟨2,2⟩,⟨2,6⟩,⟨6,2⟩,⟨18,6⟩,⟨16,4⟩]
    let c : Fin 5 → GaussianInt := ![⟨1,2⟩,⟨3,6⟩,⟨3,-2⟩,⟨17,6⟩,⟨19,8⟩]
    let p : GaussianInt := ⟨1,1⟩; let n : Fin 5 → ℕ := ![3,3,3,3,4]
    ∀ j, a j^2+b j^2=c j^2 ∧ IsCoprime (a j) (b j) ∧ IsCoprime (a j) (c j) ∧
      IsCoprime (b j) (c j) ∧ (p^(n j)∣b j ∧ ¬p^(n j+1)∣b j) ∧
      ∀ v Z W : GaussianInt, (v*(Z^2-W^2),2*v*Z*W,v*(Z^2+W^2))=(a j,b j,c j) ↔
        ∃! k : Fin 4, v=(unitVal k)^2 ∧ Z=unitVal k*z j ∧ W=unitVal k*w j := by
  dsimp only; intro j; refine ⟨(show ∀ j, a j^2+b j^2=c j^2 by decide +kernel) j,
    copab j,copac j,copbc j,divs j,?_⟩
  intro v Z W; change triple v Z W=(a j,b j,c j) ↔ _
  have eq : ∀ j, triple 1 (z j) (w j)=(a j,b j,c j) := by decide +kernel
  rw [← eq]; exact fibers _ _ ((show ∀ j, z j≠0 by decide +kernel) j) (copzw j) v Z W

end MetaMathlibExt
