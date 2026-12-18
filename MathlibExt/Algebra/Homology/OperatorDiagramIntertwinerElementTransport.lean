/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OperatorDiagramCokernelElementCharts

/-!
# Original kernel elements and cokernel classes under diagram intertwiners

A natural coefficient map commuting with the actual endomorphisms induces
the native kernel and cokernel maps. Their pointwise readers retain the
original coefficient morphism and its actual range and kernel equations.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uJ vJ vM

namespace MathlibExt.OperatorDiagram

open CategoryTheory CategoryTheory.Limits

variable {R : Type uR} [Ring R]
variable {J : Type uJ} [Category.{vJ} J]
variable {F G : J ⥤ ModuleCat.{vM} R}

/-- **A natural intertwiner retains its actual pointwise operator square.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G\). The
coefficient maps are \(u:F\to G\), satisfying the displayed actual intertwining equations.

For \(b:F\to F\), \(c:G\to G\), and \(u:F\to G\) with \(bu=uc\), the
carrier maps satisfy \(u_j\circ b_j=c_j\circ u_j\) for every \(j\in J\).

Source: derived here.
-/
theorem intertwiner_component (b : F ⟶ F) (c : G ⟶ G) (u : F ⟶ G)
    (h : b ≫ u = u ≫ c) (j : J) :
    (u.app j).hom.comp (b.app j).hom = (c.app j).hom.comp (u.app j).hom := by
  exact congrArg (fun f : F.obj j ⟶ G.obj j => f.hom) (NatTrans.congr_app h j)

/-- **The native kernel transport keeps the original coefficient component.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G\). The
coefficient maps are \(u:F\to G\), satisfying the displayed actual intertwining equations.

For the same \(b,c,u,h\), the square after inclusion is
\(K(u)_j(\iota_c)_j=(\iota_b)_j u_j\). The native kernel map is the actual
`kernel.map b c u u h`, without a chosen replacement morphism.

Source: derived here.
-/
theorem kernelIntertwiner_component_square (b : F ⟶ F) (c : G ⟶ G)
    (u : F ⟶ G) (h : b ≫ u = u ≫ c) (j : J) :
    (kernel.map b c u u h).app j ≫ (kernel.ι c).app j =
      (kernel.ι b).app j ≫ u.app j := by
  have hs : kernel.map b c u u h ≫ kernel.ι c = kernel.ι b ≫ u := by
    simp only [kernel.map, kernel.lift_ι]
  exact NatTrans.congr_app hs j

/-- **The original kernel chart reads transport as the original map.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G\). The
coefficient maps are \(u:F\to G\), satisfying the displayed actual intertwining equations.

For \(q\in(\ker b)_j\), write \(\kappa_b,\kappa_c\) for the earned pointwise
kernel charts. Then \(\kappa_c(K(u)_j q)\) has carrier
\(u_j((\iota_b)_j q)\), with the actual target-kernel witness.

Source: derived here.
-/
theorem kernelIntertwiner_chart_value (b : F ⟶ F) (c : G ⟶ G)
    (u : F ⟶ G) (h : b ≫ u = u ≫ c) (j : J) (q : (kernel b).obj j) :
    ((kernelElementChart G c j).hom ((kernel.map b c u u h).app j q) : G.obj j) =
      u.app j ((kernel.ι b).app j q) := by
  rw [kernelElementChart_value]
  exact congrArg (fun f : (kernel b).obj j ⟶ G.obj j => f q)
    (kernelIntertwiner_component_square b c u h j)

/-- **The native cokernel transport keeps the original class square.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G\). The
coefficient maps are \(u:F\to G\), satisfying the displayed actual intertwining equations.

For \(b,c,u,h\), one has \((\pi_b)_j C(u)_j=u_j(\pi_c)_j\), using the
native `cokernel.map b c u u h` and the original projections.

Source: derived here.
-/
theorem cokernelIntertwiner_component_square (b : F ⟶ F) (c : G ⟶ G)
    (u : F ⟶ G) (h : b ≫ u = u ≫ c) (j : J) :
    (cokernel.π b).app j ≫ (cokernel.map b c u u h).app j =
      u.app j ≫ (cokernel.π c).app j := by
  have hs : cokernel.π b ≫ cokernel.map b c u u h = u ≫ cokernel.π c := by
    simp only [cokernel.map, cokernel.π_desc]
  exact NatTrans.congr_app hs j

/-- **The cokernel chart reads the original transported representative.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F,G:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F, c:G\to G\). The
coefficient maps are \(u:F\to G\), satisfying the displayed actual intertwining equations.

For \(q\in F_j\), the earned target chart reads the transported class as
\(\chi_c(C(u)_j(\pi_j(q)))=[u_jq]\in G_j/\operatorname{range}(c_j)\).

Source: derived here.
-/
theorem cokernelIntertwiner_chart_value (b : F ⟶ F) (c : G ⟶ G)
    (u : F ⟶ G) (h : b ≫ u = u ≫ c) (j : J) (q : F.obj j) :
    (cokernelElementChart G c j).hom
        ((cokernel.map b c u u h).app j ((cokernel.π b).app j q)) =
      (c.app j).hom.range.mkQ (u.app j q) := by
  have hs := congrArg (fun f : F.obj j ⟶ (cokernel c).obj j => f q)
    (cokernelIntertwiner_component_square b c u h j)
  rw [hs]
  exact cokernelElementChart_project_value G c j (u.app j q)

/-- **The original operator induces zero on its native kernel.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F\).

For a diagram endomorphism \(b:F\to F\), the intertwiner \(u=b\) has the
actual kernel transport \(K(b)=0\), because the original kernel inclusion is killed by \(b\).

Source: derived here.
-/
theorem kernel_operator_intertwiner_zero (b : F ⟶ F) :
    kernel.map b b b b rfl = 0 := by
  apply (cancel_mono (kernel.ι b)).mp
  simp only [kernel.map, kernel.lift_ι, kernel.condition, zero_comp]

/-- **The original operator induces zero on its native cokernel.**
Let \(R\) be a ring and \(J\) a category, with independent ring, diagram and module carrier
universes. Take \(F:J\to\mathrm{Mod}_R\). The actual operators are \(b:F\to F\).

For the same \(b\), the actual coefficient intertwiner \(u=b\) has
\(C(b)=0\); this follows from the original cokernel projection, not from \(b=0\).

Source: derived here.
-/
theorem cokernel_operator_intertwiner_zero (b : F ⟶ F) :
    cokernel.map b b b b rfl = 0 := by
  apply (cancel_epi (cokernel.π b)).mp
  simp only [cokernel.map, cokernel.π_desc, cokernel.condition, comp_zero]

end MathlibExt.OperatorDiagram
