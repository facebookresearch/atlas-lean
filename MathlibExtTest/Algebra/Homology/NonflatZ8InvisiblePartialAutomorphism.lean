/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Homology.NonflatZ8FullExactDiagramCoefficients

/-!
# Separate native kernel and cokernel actions lose actual extension coefficients

Coefficient two is zero on the separate kernel/cokernel, while the full
exact rows detect it. Coefficient three acts identically on these two
partial objects but gives a nonidentity earned full exact-diagram automorphism.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.NonflatZ8ExactDiagram

open CategoryTheory CategoryTheory.Limits MathlibExt.OperatorDiagram

/-- **The actual canonical coefficients have their native partial kernel action.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For \(F,b\) over the original \(\mathbb Z/8\)-module, compose the earned
centralizer conversion with the published native kernel additive map.
This is the actual coefficient action on \(\ker b.\mathrm{asHom}\).

Source: derived here.
-/
def partialKernel : Subring.centralizer ({b} : Set (End F)) →+
    (kernel b.asHom ⟶ kernel b.asHom) :=
  (kernelIntertwinerAddMonoidHom b.asHom b.asHom).comp
    (canonicalCentralizerIntertwinerAddMonoidHom b)

/-- **The actual canonical coefficients have their native partial cokernel action.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For the same original \(F,b\), the earned additive composition gives the
actual action on \(\operatorname{coker}b.\mathrm{asHom}\), with original quotient classes.

Source: derived here.
-/
def partialCokernel : Subring.centralizer ({b} : Set (End F)) →+
    (cokernel b.asHom ⟶ cokernel b.asHom) :=
  (cokernelIntertwinerAddMonoidHom b.asHom b.asHom).comp
    (canonicalCentralizerIntertwinerAddMonoidHom b)

/-- **The original nonzero coefficient two vanishes on its native kernel.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For \(u_2=b\ne0\), the actual action is \(K(b)=0\), because the original
kernel inclusion is killed by the original operator.

Source: derived here.
-/
theorem partialKernel_u2_zero : partialKernel u2 = 0 := by
  change kernel.map b.asHom b.asHom b.asHom b.asHom rfl = 0
  exact kernel_operator_intertwiner_zero b.asHom

/-- **The original nonzero coefficient two vanishes on its native cokernel.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For the same actual \(u_2=b\), the native class action is \(C(b)=0\)
although the full exact-diagram representations retain \(u_2\ne0\).

Source: derived here.
-/
theorem partialCokernel_u2_zero : partialCokernel u2 = 0 := by
  change cokernel.map b.asHom b.asHom b.asHom b.asHom rfl = 0
  exact cokernel_operator_intertwiner_zero b.asHom

/-- **The original identity coefficient acts identically on the native kernel.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For \(1\in\operatorname{Cent}(\{b\})\), the actual kernel map is
\(K(1)=\mathrm{id}_{\ker b}\), by the native identity coefficient square.

Source: derived here.
-/
theorem partialKernel_one : partialKernel 1 = 𝟙 (kernel b.asHom) := by
  change kernel.map b.asHom b.asHom (𝟙 F) (𝟙 F) _ = 𝟙 _
  exact kernel.map_id b.asHom (𝟙 F) (by simp)

/-- **The original identity coefficient acts identically on the native cokernel.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For the same \(1\), the actual class map is \(C(1)=\mathrm{id}_{\operatorname{coker}b}\).
All quotient objects remain the native original cokernel.

Source: derived here.
-/
theorem partialCokernel_one : partialCokernel 1 = 𝟙 (cokernel b.asHom) := by
  change cokernel.map b.asHom b.asHom (𝟙 F) (𝟙 F) _ = 𝟙 _
  exact cokernel.map_id b.asHom (𝟙 F) (by simp)

/-- **The earned nonidentity coefficient-three unit is invisible on the separate kernel.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

For \(u_3=1+u_2\), the actual additive kernel assignment gives
\(K(u_3)=K(1)+K(u_2)=\mathrm{id}\), while the full native automorphism is nonidentity.

Source: derived here.
-/
theorem partialKernel_u3_identity : partialKernel u3 = 𝟙 (kernel b.asHom) := by
  rw [u3, map_add, partialKernel_one, partialKernel_u2_zero, add_zero]

/-- **The same nonidentity coefficient unit is invisible on the separate cokernel.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

The actual additive class action gives \(C(u_3)=\mathrm{id}\), even though
the full native range/cokernel diagram automorphism retains the original coefficient three.

Source: derived here.
-/
theorem partialCokernel_u3_identity : partialCokernel u3 = 𝟙 (cokernel b.asHom) := by
  rw [u3, map_add, partialCokernel_one, partialCokernel_u2_zero, add_zero]

/-- **The two separate partial coefficient actions are not jointly faithful.**
Work with the original constant walking-parallel-pair diagram \(F\) over \(\mathbb Z\), carrier
\(\mathbb Z/8\), operator \(b=2\,\mathrm{id}_F\), canonical coefficient \(u_2=b\), and
\(u_3=1+u_2\).

The actual nonzero \(u_2\) and zero coefficient have the same pair
\((K(u),C(u))=(0,0)\), while both full native exact-diagram representations are faithful.

Source: derived here.
-/
theorem partial_actions_not_jointly_injective :
    ¬ Function.Injective (fun u : Subring.centralizer ({b} : Set (End F)) =>
      (partialKernel u, partialCokernel u)) := by
  intro h
  apply u2_nonzero
  apply h
  simp only [partialKernel_u2_zero, partialCokernel_u2_zero, map_zero]

end MathlibExtTest.NonflatZ8ExactDiagram
