/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.GroupPathFiberChart
import Mathlib.Topology.UniformSpace.CompactConvergence
import Mathlib.Tactic

/-! # Compact-open coordinates for all sections -/
noncomputable section
open CategoryTheory TopCat ContinuousMap Topology Set Filter Function
open scoped Uniformity SetRel
universe u

namespace PathFiberSection

private lemma continuous_graph {A Z : Type*} [TopologicalSpace A] [TopologicalSpace Z] [R1Space Z] :
    Continuous (fun f : C(A, Z) ↦ (ContinuousMap.id A).prodMk f) := by
  rw [continuous_iff_continuousAt]; intro f
  apply (tendsto_compactOpen_iff_forall ..).mpr; intro K hK
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  apply Continuous.tendsto
  apply continuous_of_continuous_uncurry
  exact (continuous_subtype_val.comp continuous_snd).prodMk
    (continuous_eval.comp (((continuous_restrict K).comp continuous_fst).prodMk continuous_snd))

variable {X G : TopCat.{u}} [Group G] [IsTopologicalGroup G] (f : X ⟶ G)
local notation "F" => homotopyFiber f 1
local notation "π" => homotopyFiberToTotal f 1
local notation "Sections " A:arg h:arg =>
  {v : C(A, homotopyFiber h 1) // Function.RightInverse v (homotopyFiberToTotal h 1)}
local notation "Ω" => Path (1 : G) 1
variable (s : Sections X f)

private def readLoop : C(F, Ω) := ContinuousMap.snd.comp (ContinuousMap.ofClass (chart f s))

private def fromGraph (l : C(X, Ω)) :=
  (ContinuousMap.ofClass (chart f s).symm).comp ((ContinuousMap.id X).prodMk l)

/-- **Compact-open coordinates for the space of all sections.**
Let $f\colon X\to G$ be a continuous map into a topological group, and let $s$ be a strict
continuous section of the projection from the homotopy fiber of $f$ over $1$ to $X$. For
$x\in X$ write $s_x$ for the path stored in $s(x)$, read on $[0,1]$; it runs from $f(x)$ to
$1$. This is the homeomorphism from the space of strict continuous sections (a subspace of
the compact-open space of maps from $X$ to the homotopy fiber) to the compact-open space of
continuous maps from $X$ to the space $\Omega G$ of loops at $1$ that sends a section $r$ to
the loop field $x\mapsto(t\mapsto s_x(t)^{-1}\,r_x(t))$. Its inverse sends a loop field
$\ell$ to the section whose path over $x$ is $t\mapsto s_x(t)\,\ell(x)(t)$.

Source: Derived here for topological-group-valued maps in the actual path-space model.
See A. Hatcher, *Algebraic Topology*, author's online edition, §4.3, pp. 407, 412 and
Exercise 22 on p. 420 ([PDF](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf)). -/
public def sectionChart : (Sections X f) ≃ₜ C(X, Ω) where
  toFun r := (readLoop f s).comp r.val
  invFun l := ⟨fromGraph f s l, fun x ↦ chart_symm_base f s x (l x)⟩
  left_inv r := by
    apply Subtype.ext; ext x; apply (chart f s).injective
    change chart f s ((chart f s).symm (x, (chart f s (r.val x)).2)) = chart f s (r.val x)
    rw [(chart f s).apply_symm_apply]; exact Prod.ext ((chart_base f s _).trans (r.2 x)).symm rfl
  right_inv l := by
    ext x t; exact congrArg (fun z : X × Ω ↦ z.2 t) ((chart f s).apply_symm_apply (x, l x))
  continuous_toFun := (continuous_postcomp _).comp continuous_subtype_val
  continuous_invFun := by
    let _ : UniformSpace G := IsTopologicalGroup.rightUniformSpace G
    let _ : UniformSpace Ω := UniformSpace.comap Path.toContinuousMap inferInstance
    apply Continuous.subtype_mk
    exact (continuous_postcomp (ContinuousMap.ofClass (chart f s).symm)).comp continuous_graph

public theorem sectionChart_apply (r : Sections X f) (x : X) (t) : sectionChart f s r x t =
    (trace f (s.val x) t)⁻¹ * trace f (r.val x) t := by
  change (chart f s (r.val x)).2 t = _; rw [chart_loop, r.2]

public theorem sectionChart_symm (l : C(X, Ω)) (x : X) (t) :
    trace f (((sectionChart f s).symm l).val x) t = trace f (s.val x) t * l x t :=
      chart_symm_trace ..

end PathFiberSection
end
