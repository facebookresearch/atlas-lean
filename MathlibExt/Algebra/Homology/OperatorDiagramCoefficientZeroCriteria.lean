/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorDiagramIntertwinerAdditivity

/-!
# Exact original kernel and quotient zero criteria for diagram coefficients

The actual kernel transport vanishes exactly when the coefficient kills
the original pointwise kernels. Cokernel transport vanishes exactly when
the coefficient lands in the actual target ranges, without a flatness premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uJ vJ vM

namespace MathlibExt.OperatorDiagram

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R]
variable {J : Type uJ} [Category.{vJ} J]
variable {F G : J ⥤ ModuleCat.{vM} R}

/-- **Cokernel transport is zero exactly when every coefficient value lies in the target range.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G\). The
coefficient maps are \(u:F\to G\), satisfying the displayed actual intertwining equations.

Let \(b:F\to F\), \(c:G\to G\), and \(u:F\to G\) satisfy \(bu=uc\).
Then \(C(u)=0\) if and only if \(u_j(q)\in\operatorname{range}(c_j)\)
for every \(j\in J\) and \(q\in F_j\). The criterion detects the actual classes.

Source: derived here.
-/
theorem cokernelIntertwiner_eq_zero_iff (b : F ⟶ F) (c : G ⟶ G)
    (u : F ⟶ G) (h : b ≫ u = u ≫ c) :
    cokernel.map b c u u h = 0 ↔
      ∀ (j : J) (q : F.obj j), u.app j q ∈ (c.app j).hom.range := by
  constructor
  · intro hu j q
    apply (cokernel_project_eq_zero_iff G c j (u.app j q)).mp
    have hs := congrArg (fun f : F.obj j ⟶ (cokernel c).obj j => f q)
      (cokernelIntertwiner_component_square b c u h j)
    rw [hu] at hs
    exact hs.symm
  · intro hu
    have hs : u ≫ cokernel.π c = 0 := by
      apply NatTrans.ext'
      funext j
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      change (cokernel.π c).app j (u.app j q) = 0
      exact (cokernel_project_eq_zero_iff G c j (u.app j q)).mpr (hu j q)
    apply (cancel_epi (cokernel.π b)).mp
    simpa only [cokernel.map, cokernel.π_desc, comp_zero] using hs

/-- **Kernel transport is zero exactly when the coefficient kills every original kernel element.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G\). The
coefficient maps are \(u:F\to G\), satisfying the displayed actual intertwining equations.

For the same \(b,c,u,h\), one has \(K(u)=0\) if and only if
\(u_j(q)=0\) for every actual \(q\in\ker b_j\). The native pointwise chart
retains the original element and its kernel witness in both directions.

Source: derived here.
-/
theorem kernelIntertwiner_eq_zero_iff (b : F ⟶ F) (c : G ⟶ G)
    (u : F ⟶ G) (h : b ≫ u = u ≫ c) :
    kernel.map b c u u h = 0 ↔
      ∀ (j : J) (q : (b.app j).hom.ker), u.app j (q : F.obj j) = 0 := by
  constructor
  · intro hu j q
    have hs := congrArg (fun f : (kernel b).obj j ⟶ G.obj j =>
      f ((kernelElementChart F b j).inv q))
      (kernelIntertwiner_component_square b c u h j)
    rw [hu] at hs
    change 0 = u.app j ((kernel.ι b).app j ((kernelElementChart F b j).inv q)) at hs
    rw [kernelElementChart_inverse_value] at hs
    exact hs.symm
  · intro hu
    have hs : kernel.ι b ≫ u = 0 := by
      apply NatTrans.ext'
      funext j
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      change u.app j ((kernel.ι b).app j q) = 0
      have hq := hu j ((kernelElementChart F b j).hom q)
      rw [kernelElementChart_value] at hq
      exact hq
    apply (cancel_mono (kernel.ι c)).mp
    simpa only [kernel.map, kernel.lift_ι, zero_comp] using hs

/-- **A detected original coefficient value proves the induced cokernel map is nonzero.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G\). The
coefficient maps are \(u:F\to G\), satisfying the displayed actual intertwining equations.

For \(b,c,u,h\), if \(q\in F_j\) has \(u_jq\notin\operatorname{range}c_j\),
then the native \(C(u)\) is nonzero. The detector is the original pointwise quotient class.

Source: derived here.
-/
theorem cokernelIntertwiner_ne_zero_of_value (b : F ⟶ F) (c : G ⟶ G)
    (u : F ⟶ G) (h : b ≫ u = u ≫ c) (j : J) (q : F.obj j)
    (hq : u.app j q ∉ (c.app j).hom.range) :
    cokernel.map b c u u h ≠ 0 := by
  intro hu
  exact hq ((cokernelIntertwiner_eq_zero_iff b c u h).mp hu j q)

/-- **A detected original kernel value proves the induced kernel map is nonzero.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G\). The
coefficient maps are \(u:F\to G\), satisfying the displayed actual intertwining equations.

For an actual \(q\in\ker b_j\), if \(u_jq\ne0\), then \(K(u)\ne0\).
The source witness remains the original pointwise kernel element.

Source: derived here.
-/
theorem kernelIntertwiner_ne_zero_of_value (b : F ⟶ F) (c : G ⟶ G)
    (u : F ⟶ G) (h : b ≫ u = u ≫ c) (j : J) (q : (b.app j).hom.ker)
    (hq : u.app j (q : F.obj j) ≠ 0) :
    kernel.map b c u u h ≠ 0 := by
  intro hu
  exact hq ((kernelIntertwiner_eq_zero_iff b c u h).mp hu j q)

end MathlibExt.OperatorDiagram
