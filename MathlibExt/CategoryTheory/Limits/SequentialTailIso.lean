/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Functor.OfSequence
public meta import Mathlib.Tactic

/-!
# Removing the initial stage of an actual sequential colimit

The successor functor on the ordered natural numbers is right adjoint to
predecessor. It is therefore final. Removing the initial stage of a
forward sequence preserves its colimit, and the inverse comparison is
induced by the original successor maps of the sequence.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Limits

/-- **Successor indexing of a forward sequence.**

Regard $\mathbb N$ as its order category. Let $\sigma(r)=r+1$ and $\rho(r)=\max(r-1,0)$. For a
category $C$ and a sequence $T:\mathbb N\to C$, let $\alpha_r=T(r\to r+1)$. When colimits occur
assume $\operatorname{colim}T$ exists, with original and successor-tail legs $\iota_r$ and
$\iota'_r$. Let $\theta_T$ denote the native final-functor comparison from the original colimit
to its successor tail.

The successor functor $\sigma:\mathbb N\to\mathbb N$ has $\sigma(r)=r+1$ and the unique order
maps.

Source: derived here. -/
def sequentialSuccessor : ℕ ⥤ ℕ where
  obj n := n + 1
  map f := homOfLE (Nat.succ_le_succ (leOfHom f))

/-- **Predecessor indexing of a forward sequence.**

Regard $\mathbb N$ as its order category. Let $\sigma(r)=r+1$ and $\rho(r)=\max(r-1,0)$. For a
category $C$ and a sequence $T:\mathbb N\to C$, let $\alpha_r=T(r\to r+1)$. When colimits occur
assume $\operatorname{colim}T$ exists, with original and successor-tail legs $\iota_r$ and
$\iota'_r$. Let $\theta_T$ denote the native final-functor comparison from the original colimit
to its successor tail.

The predecessor functor $\rho:\mathbb N\to\mathbb N$ has $\rho(r)=\max(r-1,0)$ and the unique
order maps.

Source: derived here. -/
def sequentialPredecessor : ℕ ⥤ ℕ where
  obj n := n - 1
  map f := homOfLE (Nat.sub_le_sub_right (leOfHom f) 1)

/-- **Actual predecessor–successor adjunction.**

Regard $\mathbb N$ as its order category. Let $\sigma(r)=r+1$ and $\rho(r)=\max(r-1,0)$. For a
category $C$ and a sequence $T:\mathbb N\to C$, let $\alpha_r=T(r\to r+1)$. When colimits occur
assume $\operatorname{colim}T$ exists, with original and successor-tail legs $\iota_r$ and
$\iota'_r$. Let $\theta_T$ denote the native final-functor comparison from the original colimit
to its successor tail.

The actual index functors satisfy $\rho\dashv\sigma$; the unit uses $r\le\rho(r)+1$ and the
counit uses $\rho(r+1)=r$.

Source: derived here. -/
def sequentialPredecessorAdjunction : sequentialPredecessor ⊣ sequentialSuccessor where
  unit :=
    { app := fun n => homOfLE (by dsimp [sequentialPredecessor, sequentialSuccessor]; omega)
      naturality := fun _ => Subsingleton.elim _ _ }
  counit :=
    { app := fun n => homOfLE (by dsimp [sequentialPredecessor, sequentialSuccessor]; omega)
      naturality := fun _ => Subsingleton.elim _ _ }
  left_triangle_components := fun _ => Subsingleton.elim _ _
  right_triangle_components := fun _ => Subsingleton.elim _ _

/-- **Finality of successor indexing.**

Regard $\mathbb N$ as its order category. Let $\sigma(r)=r+1$ and $\rho(r)=\max(r-1,0)$. For a
category $C$ and a sequence $T:\mathbb N\to C$, let $\alpha_r=T(r\to r+1)$. When colimits occur
assume $\operatorname{colim}T$ exists, with original and successor-tail legs $\iota_r$ and
$\iota'_r$. Let $\theta_T$ denote the native final-functor comparison from the original colimit
to its successor tail.

The successor functor $\sigma$ is final, as the actual right adjoint of truncated predecessor.

Source: derived here. -/
instance sequentialSuccessor_final : Functor.Final sequentialSuccessor :=
  Functor.final_of_adjunction sequentialPredecessorAdjunction

variable {C : Type u} [Category.{v} C] (T : ℕ ⥤ C)

/-- **Actual transition into the successor tail.**

Regard $\mathbb N$ as its order category. Let $\sigma(r)=r+1$ and $\rho(r)=\max(r-1,0)$. For a
category $C$ and a sequence $T:\mathbb N\to C$, let $\alpha_r=T(r\to r+1)$. When colimits occur
assume $\operatorname{colim}T$ exists, with original and successor-tail legs $\iota_r$ and
$\iota'_r$. Let $\theta_T$ denote the native final-functor comparison from the original colimit
to its successor tail.

The original successor maps give $\alpha:T\to T\circ\sigma$, with $\alpha_r=T(r\to r+1)$.

Source: derived here. -/
def sequentialAdvance : T ⟶ sequentialSuccessor ⋙ T where
  app n := T.map (homOfLE (Nat.le_succ n))
  naturality := by
    intro i j f
    dsimp
    rw [← Functor.map_comp, ← Functor.map_comp]
    congr 1
    exact Subsingleton.elim _ _

/-- **Canonical colimit isomorphism from the original sequence to its tail.**

Regard $\mathbb N$ as its order category. Let $\sigma(r)=r+1$ and $\rho(r)=\max(r-1,0)$. For a
category $C$ and a sequence $T:\mathbb N\to C$, let $\alpha_r=T(r\to r+1)$. When colimits occur
assume $\operatorname{colim}T$ exists, with original and successor-tail legs $\iota_r$ and
$\iota'_r$. Let $\theta_T$ denote the native final-functor comparison from the original colimit
to its successor tail.

The inverse native final-functor comparison is
$\theta_T:\operatorname{colim}T\cong\operatorname{colim}(T\circ\sigma)$, with no comparison
isomorphism supplied as data.

Source: derived here. -/
def sequentialTailIso [HasColimit T] : colimit T ≅ colimit (sequentialSuccessor ⋙ T) :=
  (Functor.Final.colimitIso sequentialSuccessor T).symm

/-- **Inverse tail comparison on each original tail leg.**

Regard $\mathbb N$ as its order category. Let $\sigma(r)=r+1$ and $\rho(r)=\max(r-1,0)$. For a
category $C$ and a sequence $T:\mathbb N\to C$, let $\alpha_r=T(r\to r+1)$. When colimits occur
assume $\operatorname{colim}T$ exists, with original and successor-tail legs $\iota_r$ and
$\iota'_r$. Let $\theta_T$ denote the native final-functor comparison from the original colimit
to its successor tail.

The inverse comparison has the original readout $\theta_T^{-1}\iota'_r=\iota_{r+1}$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem sequentialTailIso_inv_ι [HasColimit T] (r : ℕ) :
    colimit.ι (sequentialSuccessor ⋙ T) r ≫ (sequentialTailIso T).inv =
      colimit.ι T (r + 1) :=
  Functor.Final.ι_colimitIso_hom sequentialSuccessor T r

/-- **Forward tail comparison on every original stage.**

Regard $\mathbb N$ as its order category. Let $\sigma(r)=r+1$ and $\rho(r)=\max(r-1,0)$. For a
category $C$ and a sequence $T:\mathbb N\to C$, let $\alpha_r=T(r\to r+1)$. When colimits occur
assume $\operatorname{colim}T$ exists, with original and successor-tail legs $\iota_r$ and
$\iota'_r$. Let $\theta_T$ denote the native final-functor comparison from the original colimit
to its successor tail.

The forward comparison is induced by the original transition:
$\theta_T\iota_r=\iota'_r\alpha_r$.

Source: derived here. -/
@[reassoc (attr := simp)]
theorem sequentialTailIso_hom_ι [HasColimit T] (r : ℕ) :
    colimit.ι T r ≫ (sequentialTailIso T).hom =
      (sequentialAdvance T).app r ≫ colimit.ι (sequentialSuccessor ⋙ T) r := by
  rw [← colimit.w T (homOfLE (Nat.le_succ r)), Category.assoc]
  change T.map (homOfLE (Nat.le_succ r)) ≫
    (colimit.ι T (sequentialSuccessor.obj r) ≫
      (Functor.Final.colimitIso sequentialSuccessor T).inv) = _
  rw [Functor.Final.ι_colimitIso_inv]
  rfl

/-- **Actual induced map of the successor transition is invertible.**

Regard $\mathbb N$ as its order category. Let $\sigma(r)=r+1$ and $\rho(r)=\max(r-1,0)$. For a
category $C$ and a sequence $T:\mathbb N\to C$, let $\alpha_r=T(r\to r+1)$. When colimits occur
assume $\operatorname{colim}T$ exists, with original and successor-tail legs $\iota_r$ and
$\iota'_r$. Let $\theta_T$ denote the native final-functor comparison from the original colimit
to its successor tail.

The actual transition-induced map satisfies
$\operatorname{colim}\alpha=(\theta_T)_{\mathrm{hom}}$.

Source: derived here. -/
theorem sequentialAdvance_colimMap [HasColimit T] :
    colimMap (sequentialAdvance T) = (sequentialTailIso T).hom := by
  apply colimit.hom_ext
  intro r
  rw [ι_colimMap, sequentialTailIso_hom_ι]

/-- **Invertibility of the actual transition on sequential colimits.**

Regard $\mathbb N$ as its order category. Let $\sigma(r)=r+1$ and $\rho(r)=\max(r-1,0)$. For a
category $C$ and a sequence $T:\mathbb N\to C$, let $\alpha_r=T(r\to r+1)$. When colimits occur
assume $\operatorname{colim}T$ exists, with original and successor-tail legs $\iota_r$ and
$\iota'_r$. Let $\theta_T$ denote the native final-functor comparison from the original colimit
to its successor tail.

The actual map
$\operatorname{colim}\alpha:\operatorname{colim}T\to\operatorname{colim}(T\circ\sigma)$ is
invertible by the earned comparison.

Source: derived here. -/
instance sequentialAdvance_colimMap_isIso [HasColimit T] :
    IsIso (colimMap (sequentialAdvance T)) := by
  rw [sequentialAdvance_colimMap]
  infer_instance

end CategoryTheory.Limits
