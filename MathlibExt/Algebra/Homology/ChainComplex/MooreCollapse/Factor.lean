/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Homology.SingleHomology
public import MathlibExt.Algebra.Homology.TensorComponentProjection
public import MathlibExt.Algebra.Homology.TensorDifferentialDownNat
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Tactic

/-!
# The reduced cellular collapse and its effect before taking products
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace ChainComplex.MooreCollapse
local notation "Z" => ModuleCat.of ℤ ℤ
variable (m n : ℕ)

abbrev step (n : ℕ) : (ComplexShape.down ℕ).Rel (n + 1) n := rfl
abbrev times := m • 𝟙 Z
abbrev moore := double (times m) (step n)
abbrev sphere := (single (ModuleCat ℤ) (ComplexShape.down ℕ) (n + 1)).obj Z
abbrev hi := doubleXIso₀ (times m) (step n)
abbrev lo := doubleXIso₁ (times m) (step n) (by omega)
abbrev pole := singleObjXSelf (ComplexShape.down ℕ) (n + 1) Z
abbrev high := (hi m n).inv (1 : ℤ)
abbrev low := (lo m n).inv (1 : ℤ)
abbrev point := (pole n).inv (1 : ℤ)

lemma d_high : (moore m n).d (n + 1) n (high m n) = (m : ℤ) • low m n := by
  rw [double_d (times m) (step n) (by omega)]
  change (lo m n).inv ((times m) ((hi m n).hom ((hi m n).inv 1))) = _
  rw [Iso.inv_hom_id_apply]; change (lo m n).inv (m • (1 : ℤ)) = _
  rw [map_nsmul]; exact (natCast_zsmul ..).symm

lemma d_low (j : ℕ) : (moore m n).d n j (low m n) = 0 := by
  rw [double_d_eq_zero₀ (times m) (step n) n j (by omega)]; rfl

def collapse : moore m n ⟶ sphere n :=
  mkHomToSingle (hi m n).hom fun j _ => by
    rw [double_d_eq_zero₁ (times m) (step n) j (n + 1) (by omega), zero_comp]

lemma collapse_high : (collapse m n).f (n + 1) (high m n) = point n := by
  unfold collapse; rw [mkHomToSingle_f]; change (pole n).inv ((hi m n).hom ((hi m n).inv 1)) = _
  rw [Iso.inv_hom_id_apply]

lemma collapse_low : (collapse m n).f n (low m n) = 0 :=
  ModuleCat.isZero_iff_subsingleton.mp (isZero_single_obj_X _ (n + 1) Z n (by omega)) |>.elim ..

/-- **The Moore collapse kills reduced integral homology in every degree.**
In the two-term cellular complex with differential $m$ from degree $n+1$ to $n$, collapse
the lower cell and send the upper cell to the generator of the sphere in degree $n+1$.
For $m>0$ this chain map is zero on homology, since the upper differential is injective
and the target has no homology in any other degree.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 3, printed p. 280, for the product obstruction. This one-factor calculation
uses the reduced cellular model; the extension to lower degree zero is algebraic. -/
lemma collapse_homology (hm : 0 < m) (k : ℕ) : homologyMap (collapse m n) k = 0 := by
  by_cases hk : k = n + 1
  · subst k
    have : Mono (times m) := (ModuleCat.mono_iff_injective _).mpr fun a b h =>
      nsmul_right_injective hm.ne' (show m • (a : ℤ) = m • (b : ℤ) from h)
    have md : Mono ((moore m n).d (n + 1) n) := by
      rw [double_d (times m) (step n) (by omega)]; infer_instance
    have h : (moore m n).ExactAt (n + 1) := by
      rw [exactAt_iff' (moore m n) (j := n + 1) (i := n + 2) (k := n) (by simp) (by simp)]
      apply (ShortComplex.exact_iff_mono _ ?_).mpr md
      exact double_d_eq_zero₀ _ (step n) _ _ (by omega)
    exact h.isZero_homology.eq_of_src _ _
  · exact (isZero_single_obj_homology (.down ℕ) _ Z _ hk).eq_of_tgt _ _

end ChainComplex.MooreCollapse
