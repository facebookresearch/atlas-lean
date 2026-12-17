/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.TwoCellComplex
public import Mathlib.Algebra.Homology.ShortComplex.Abelian

/-!
# Kernel and cokernel charts for a two-cell complex

For $K=(X\xrightarrow dX)$ in an abelian category, $H^0(K)$ is the kernel of $d$
and $H^1(K)$ is its cokernel. The charts below retain the original cycle inclusion
and quotient projection, so actual elements and morphisms can be read through them.

Source: derived here.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex.TwoCell

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (X : C) (d : X ⟶ X)

/-- **Degree-zero short complex.** Its incoming map is zero and its outgoing map is
exactly the original differential $d$.

Source: derived here.
-/
lemma sc_zero_f : ((constant X d).sc 0).f = 0 := by
  change (constant X d).d (shape.prev 0) 0 = 0
  simp

lemma sc_zero_g : ((constant X d).sc 0).g = d := by
  change (constant X d).d 0 (shape.next 0) = d
  simp

/-- **Degree-one short complex.** Its incoming map is the original $d$, and its
outgoing map is zero.

Source: derived here.
-/
lemma sc_one_f : ((constant X d).sc 1).f = d := by
  change (constant X d).d (shape.prev 1) 1 = d
  simp

lemma sc_one_g : ((constant X d).sc 1).g = 0 := by
  change (constant X d).d 1 (shape.next 1) = 0
  simp

/-- **Actual kernel homology data.** In degree zero take the kernel of the original
$d$ as both cycles and homology, with identity class projection.

Source: derived here.
-/
def kernelData : ((constant X d).sc 0).LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofIsLimitKernelFork _ (sc_zero_f X d)
    (KernelFork.ofι (kernel.ι d) (by rw [sc_zero_g]; exact kernel.condition d))
    (by simpa only [sc_zero_g] using kernelIsKernel d)

/-- **Actual cokernel homology data.** In degree one take $X$ as cycles and the
cokernel of the original $d$ as homology, with the original quotient projection.

Source: derived here.
-/
def cokernelData : ((constant X d).sc 1).LeftHomologyData :=
  ShortComplex.LeftHomologyData.ofIsColimitCokernelCofork _ (sc_one_g X d)
    (CokernelCofork.ofπ (cokernel.π d) (by rw [sc_one_f]; exact cokernel.condition d))
    (by simpa only [sc_one_f] using cokernelIsCokernel d)

/-- **Kernel chart.** The canonical degree-zero homology object is isomorphic to
$\ker d$, using the actual kernel homology data.

Source: derived here.
-/
def homologyZeroIso : (constant X d).homology 0 ≅ kernel d :=
  (kernelData X d).homologyIso

/-- **Cokernel chart.** The canonical degree-one homology object is isomorphic to
$\operatorname{coker}d$, using the actual cokernel homology data.

Source: derived here.
-/
def homologyOneIso : (constant X d).homology 1 ≅ cokernel d :=
  (cokernelData X d).homologyIso

/-- **Original degree-zero cycle inclusion.** The kernel chart identifies the
canonical cycle inclusion with $\ker d\hookrightarrow X$.

Source: derived here.
-/
@[reassoc]
lemma kernelCyclesIso_hom_i :
    (kernelData X d).cyclesIso.hom ≫ kernel.ι d = (constant X d).iCycles 0 :=
  (kernelData X d).cyclesIso_hom_comp_i

/-- **Original degree-zero class projection.** Composing the actual class map with
the kernel chart gives the actual cycles-to-kernel comparison.

Source: derived here.
-/
@[reassoc]
lemma homologyπ_zero_chart :
    (constant X d).homologyπ 0 ≫ (homologyZeroIso X d).hom =
      (kernelData X d).cyclesIso.hom := by
  simpa using (kernelData X d).homologyπ_comp_homologyIso_hom

/-- **Original degree-one class projection.** The cokernel chart turns the canonical
class map into the original projection $X\to\operatorname{coker}d$.

Source: derived here.
-/
@[reassoc]
lemma homologyπ_one_chart :
    (constant X d).homologyπ 1 ≫ (homologyOneIso X d).hom =
      (cokernelData X d).cyclesIso.hom ≫ cokernel.π d :=
  (cokernelData X d).homologyπ_comp_homologyIso_hom

/-- **Cycle of an actual kernel map.** If $a:W\to X$ satisfies $ad=0$, its original
homology class is carried by the kernel chart to the actual kernel lift of $a$.

Source: derived here.
-/
@[reassoc]
lemma liftCycles_zero_chart {W : C} (a : W ⟶ X) (ha : a ≫ d = 0) :
    (constant X d).liftCycles a 1 next_zero ha ≫
      (constant X d).homologyπ 0 ≫ (homologyZeroIso X d).hom = kernel.lift d a ha := by
  rw [Category.assoc, homologyπ_zero_chart]
  apply (cancel_mono (kernel.ι d)).1
  simp only [Category.assoc, kernelCyclesIso_hom_i, liftCycles_i, kernel.lift_ι]

/-- **Class of an actual element map.** In degree one the original cycle lift of
$a:W\to X$ has class $a\pi_d$ in the actual cokernel.

Source: derived here.
-/
@[reassoc]
lemma liftCycles_one_chart {W : C} (a : W ⟶ X) :
    (constant X d).liftCycles a 1 next_one (by simp) ≫
      (constant X d).homologyπ 1 ≫ (homologyOneIso X d).hom = a ≫ cokernel.π d := by
  rw [Category.assoc, homologyπ_one_chart, ← Category.assoc]
  congr 1
  apply (cancel_mono (cokernelData X d).i).1
  simp only [Category.assoc, ShortComplex.LeftHomologyData.cyclesIso_hom_comp_i,
    liftCycles_i]
  simp [cokernelData]

end HomologicalComplex.TwoCell
