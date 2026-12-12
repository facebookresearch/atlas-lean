/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.ParallelMaps.Torus
public import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic

/-!
# The kernel and cokernel in the homology of an attached cylinder
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace HomotopyCoequalizer
universe u
variable {X Y : TopCat.{u}} (f g : X ⟶ Y) (R : AddCommGrpCat.{u}) (n : ℤ)

abbrev diff := induced f R n - induced g R n
abbrev push := ((H R n).map (j f g)).hom
abbrev residue := (A Y R n) ⧸ (diff f g R n).range
abbrev equalizer := (diff f g R n).ker

private lemma ker_push : (push f g R n).ker = (diff f g R n).range :=
  Function.Exact.addMonoidHom_ker_eq (f := diff f g R n) (g := push f g R n)
    (exact_sequence f g R n).1

@[no_expose] def inject : residue f g R n →+ AZ f g R n :=
  (QuotientAddGroup.kerLift (push f g R n)).comp
    (QuotientAddGroup.quotientAddEquivOfEq (ker_push f g R n).symm).toAddMonoidHom
lemma inject_mk (b : A Y R n) : inject f g R n (QuotientAddGroup.mk b) = push f g R n b := by
  unfold inject; rfl

def onto : AZ f g R n →+ ↥(equalizer f g R (n - 1)) :=
  (boundary f g R n).codRestrict _ (exact_sequence f g R n).2.2.apply_apply_eq_zero

/-- **The homology of the attached cylinder is an extension of a kernel by a cokernel.**
In degree $n$ the cokernel of $f_*-g_*$ on degree-$n$ homology injects into the homology of
$Z$. Its image is the kernel of the surjection onto the kernel of $f_*-g_*$ in degree
$n-1$. The injection sends a coset to the class induced by the target inclusion, and the
surjection is the connecting map with its codomain restricted. No splitting is asserted.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §2.2, Example 2.48, printed pp. 151–152, for the long exact
sequence and the Klein-bottle extension. The general short exact sequence is derived here. -/
theorem extension : Function.Injective (inject f g R n) ∧
    Function.Exact (inject f g R n) (onto f g R n) ∧ Function.Surjective (onto f g R n) := by
  refine ⟨(QuotientAddGroup.kerLift_injective (push f g R n)).comp
    (QuotientAddGroup.quotientAddEquivOfEq (ker_push f g R n).symm).injective, ?_, ?_⟩
  · intro z; constructor
    · intro hz; have h : boundary f g R n z = 0 := congrArg Subtype.val hz
      obtain ⟨b,hb⟩ := ((exact_sequence f g R n).2.1 z).mp h
      exact ⟨QuotientAddGroup.mk b, (inject_mk f g R n b).trans hb⟩
    · rintro ⟨q,rfl⟩; obtain ⟨b,rfl⟩ := QuotientAddGroup.mk_surjective q
      apply Subtype.ext; rw [inject_mk]; exact (exact_sequence f g R n).2.1.apply_apply_eq_zero b
  · rintro ⟨v,hv⟩; obtain ⟨z,hz⟩ := ((exact_sequence f g R n).2.2 v).mp hv
    exact ⟨z,Subtype.ext hz⟩

end HomotopyCoequalizer
