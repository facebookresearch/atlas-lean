/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Root gaps confused with an unreported fold stride

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses polynomial evaluations for code symbols. Symmetric
outer products and their hidden common stride are introduced here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CommonFoldQuadraticGapSwap

/-- **Two outer values of a monic quadratic multiplied by a private gain.**
At key $x$, sample at $x-h$ and $x+h$. The word is $(x-c)^2-v$: for
$v>0$ its two real roots have half-separation $\sqrt v$; a negative $v$
does not represent a real root pair. Neither sampled symbol is reported alone.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses polynomial evaluation symbols. Here two neighboring
real evaluations are combined by multiplication before the address bank is read. -/
noncomputable def outer (g c v h x : ℝ) :=
  g * (((x-h-c)^2-v)*((x+h-c)^2-v))

private theorem formula (g c v h x : ℝ) : outer g c v h x=
    g*((x-c)^4-2*(h^2+v)*(x-c)^2+(h^2-v)^2) := by unfold outer; ring

private theorem single (g c v h G C V H : ℝ) (pg : 0 < g)
    (obs : ∀ x ∈ [(0 : ℝ), 1, -1, 2, -2], outer g c v h x = outer G C V H x) :
    g=G ∧ c=C ∧ h^2+v=H^2+V ∧ (h^2-v)^2=(H^2-V)^2 := by
  have z := obs 0 (by norm_num); have p := obs 1 (by norm_num); have m := obs (-1) (by norm_num)
  have r := obs 2 (by norm_num); have l := obs (-2) (by norm_num)
  simp only [formula] at z p m r l
  have gg : g=G := by linear_combination (r+l-4*p-4*m+6*z)/24
  subst G
  have cc : c=C := by apply mul_left_cancel₀ pg.ne'; linear_combination -(r-l-2*p+2*m)/48
  subst C
  have ss : h^2+v=H^2+V := by apply mul_left_cancel₀ pg.ne'; linear_combination -(p+m-2*z)/4
  rw [ss] at z
  exact ⟨rfl,rfl,ss,by apply mul_left_cancel₀ pg.ne'; linear_combination z⟩

/-- **A second fold stride is possible only for a bank with one common positive root gap.**
On a nonempty named bank compare two collections of monic real quadratics.
The centers and root parameters are private to each channel, as are strictly
positive meter gains. Each fit uses one strictly positive stride for the whole
bank. Equality of the products at zero, plus and minus one, and plus and minus
two identifies the gains and centers. Either the stride and all root parameters
agree, or every reference root parameter is the rival stride squared and
every rival root parameter is the reference stride squared. Both alternatives
preserve the readings at every real key. Thus a negative root parameter or two
distinct reference parameters preclude a different stride.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan builds codewords by evaluating a message polynomial. An
unknown sampling stride and true separation of roots enter this product readout on symmetric
terms. -/
theorem bank {I : Type*} (o : I) (g c v G C V : I → ℝ) (h H : ℝ)
    (stride : 0 < h ∧ 0 < H) (gain : ∀ i, 0 < g i ∧ 0 < G i) :
    let obs := fun x ↦ ∀ i,outer (g i) (c i) (v i) h x=outer (G i) (C i) (V i) H x
    let fitted := g=G ∧ c=C ∧ ((h=H ∧ v=V) ∨ ∀ i,v i=H^2 ∧ V i=h^2)
    ((∀ x∈[(0:ℝ),1,-1,2,-2],obs x) ↔ fitted) ∧
      (fitted ↔ ∀ x,obs x) ∧ (fitted → h≠H → ∀ i,0<v i ∧ v i=v o) := by
  intro obs fitted
  have suff (fit : fitted) (x : ℝ) : obs x := by
    intro i; rcases fit with ⟨rfl,rfl,⟨rfl,rfl⟩|twin⟩
    · rfl
    · rw [formula,formula,(twin i).1,(twin i).2]; ring
  have need (read : ∀ x∈[(0:ℝ),1,-1,2,-2],obs x) : fitted := by
    have get i := single (g i) (c i) (v i) h (G i) (C i) (V i) H (gain i).1 (fun x hx ↦ read x hx i)
    refine ⟨funext fun i ↦ (get i).1,funext fun i ↦ (get i).2.1,?_⟩
    by_cases e : h=H
    · left; refine ⟨e,funext fun i ↦ ?_⟩; have s := (get i).2.2.1; rw [e] at s; linarith only [s]
    · right; intro i; have s := (get i).2.2.1
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (get i).2.2.2 with z|z
      · exact (e (by nlinarith only [s,z,stride.1,stride.2])).elim
      · exact ⟨by linarith only [s,z],by linarith only [s,z]⟩
  refine ⟨⟨need,fun h x _ ↦ suff h x⟩,⟨suff,fun h ↦ need (fun x _ ↦ h x)⟩,?_⟩
  rintro ⟨_,_,⟨e,_⟩|all⟩ ne i
  · contradiction
  · rw [(all i).1,(all o).1]; exact ⟨sq_pos_of_pos stride.2,rfl⟩

end MathlibExt.InformationTheory.CommonFoldQuadraticGapSwap
