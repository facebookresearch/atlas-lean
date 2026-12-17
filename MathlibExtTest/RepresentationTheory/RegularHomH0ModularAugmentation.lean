/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.RegularHomH0ExactFaithful
public import MathlibExtTest.RepresentationTheory.ModularRegularAugmentation

/-!
# **The actual regular-Hom twist restores modular coefficient epimorphisms**

Keep the original \(C_2\)-representations over \(k=\mathbf Z/4\mathbf Z\): the regular
\(R=k[C_2]\), trivial \(B=k\), and canonical augmentation \(\varepsilon:R\to B\).
Untwisted \(H^0(C_2,\varepsilon)\) is not epic. The actual regular-Hom twist is naturally
the underlying module, and has the original explicit lift
\(e_R^{-1}(a[1])\mapsto e_B^{-1}(a)\) for every \(a\in k\).
In particular the nonzero class \(e_B^{-1}(1)\) is attained by the actual twisted map.
No group-order unit is used; the original scalar \(2\in k\) remains noninvertible.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Limits groupCohomology RationalRegularAveraging ModularRegularAugmentation

namespace RegularHomH0Modular

/-- **The actual modular regular-Hom coefficient functor.**
It is the original \(F(A)=H^0(C_2,\operatorname{Hom}_k(k[C_2],A))\), for \(k=\mathbf Z/4\mathbf Z\).

Source: derived here. -/
abbrev F : Rep (ZMod 4) G ⥤ ModuleCat (ZMod 4) :=
  regularHomH0Functor (k := ZMod 4) (G := G)

/-- **Every original modular coefficient has its actual regular-Hom inverse class.**
For \(a\in A\), this is the original class \(e_A^{-1}(a)\).

Source: derived here. -/
abbrev coefficientClass (A : Rep (ZMod 4) G) (a : A) : F.obj A :=
  (regularHomH0Iso A).inv a

/-- **The original regular basis lifts every target class through the twisted augmentation.**
For \(a\in k\), the actual map satisfies
\(F(\varepsilon)(e_R^{-1}(a[1]))=e_B^{-1}(a)\).

Source: derived here. -/
theorem augmentation_lift (a : ZMod 4) :
    F.map ε (coefficientClass R (MonoidAlgebra.single (1 : G) a)) = coefficientClass B a := by
  have h := congrArg (fun f => f (MonoidAlgebra.single (1 : G) a))
    (regularHomH0Iso_inv_naturality ε)
  change coefficientClass B (ε.hom (MonoidAlgebra.single (1 : G) a)) =
    F.map ε (coefficientClass R (MonoidAlgebra.single (1 : G) a)) at h
  rw [regularAugmentation_single] at h
  exact h.symm

/-- **The actual twisted modular augmentation is epic.**
The displayed original basis lifts make \(F(\varepsilon):F(R)\to F(B)\) surjective.

Source: derived here. -/
theorem augmentation_twisted_epi : Epi (F.map ε) := by
  apply (ModuleCat.epi_iff_surjective _).2
  intro z
  refine ⟨coefficientClass R (MonoidAlgebra.single (1 : G) ((regularHomH0Iso B).hom z)), ?_⟩
  rw [augmentation_lift]
  exact congrArg (fun f => f z) (regularHomH0Iso B).hom_inv_id

/-- **The actual target class of one is nonzero.**
The original reader sends \(e_B^{-1}(1)\) to the nonzero element \(1\in\mathbf Z/4\mathbf Z\).

Source: derived here. -/
theorem coefficientClass_one_ne_zero : coefficientClass B (1 : ZMod 4) ≠ 0 := by
  intro h
  have hr := congrArg (regularHomH0Iso B).hom h
  rw [regularHomH0Iso_roundtrip, map_zero] at hr
  exact one_ne_zero hr

/-- **The actual twisted augmentation reaches an original nonzero class.**
The value of \(F(\varepsilon)\) on \(e_R^{-1}([1])\) is the original nonzero \(e_B^{-1}(1)\).

Source: derived here. -/
theorem augmentation_reaches_nonzero :
    F.map ε (coefficientClass R (MonoidAlgebra.single (1 : G) (1 : ZMod 4))) ≠ 0 := by
  rw [augmentation_lift]
  exact coefficientClass_one_ne_zero

/-- **The actual augmentation distinguishes twisted and untwisted degree-zero epimorphisms.**
The original \(\varepsilon\) and \(F(\varepsilon)\) are epic, whereas
\(H^0(C_2,\varepsilon)\) is not epic with these same modular coefficients.

Source: derived here. -/
theorem augmentation_coefficient_behaviors :
    Epi ε ∧ Epi (F.map ε) ∧ ¬ Epi (map (MonoidHom.id G) ε 0) :=
  ⟨augmentation_epi, augmentation_twisted_epi, augmentation_H0_not_epi⟩

end RegularHomH0Modular
