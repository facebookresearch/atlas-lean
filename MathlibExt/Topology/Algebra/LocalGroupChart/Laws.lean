/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Tactic

/-!
# Product laws of a homeomorphism between subsets
-/

public section
open Set Topology
namespace Topology.LocalGroupChart

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
variable {U : Set X} {V : Set Y} {W : Set Z}

/-- **A chart preserves products whose three entries are in its domain.**
For a homeomorphism between two subsets of spaces with binary operations, each equation
$m(x,y)=z$ among three points of the source must imply the corresponding equation in the
target. No closure of either subset under the operation is part of this condition.

Source: Formulated from the forward clause of O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology: Problem Textbook*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
the authors' undated copy (the copy prints no edition or year), §28′4x, definition of local
isomorphism, printed p. 153. General binary operations are used here. -/
@[expose]
def preserves (m : X → X → X) (n : Y → Y → Y) (e : U ≃ₜ V) : Prop :=
  ∀ x y z : U, m x y = z → n (e x) (e y) = e z

/-- **When the inverse preserves the law.** The inverse of $e$ preserves the laws exactly when,
for all $x,y,z$ in the source, $n(e\,x,e\,y)=e\,z$ implies $m(x,y)=z$. -/
lemma inverse_iff (m : X → X → X) (n : Y → Y → Y) (e : U ≃ₜ V) :
    preserves n m e.symm ↔ ∀ x y z : U, n (e x) (e y) = e z → m x y = z := by
  constructor
  · intro h x y z eq; simpa only [e.symm_apply_apply] using h (e x) (e y) (e z) eq
  · intro h x y z eq; exact h (e.symm x) (e.symm y) (e.symm z) (by simpa using eq)

/-- **Composition preserves laws.** If $e$ carries $m$ to $n$ and $f$ carries $n$ to $l$, then
$e$ followed by $f$ carries $m$ to $l$. -/
lemma preserves_trans {m : X → X → X} {n : Y → Y → Y} {l : Z → Z → Z}
    {e : U ≃ₜ V} {f : V ≃ₜ W} (he : preserves m n e) (hf : preserves n l f) :
    preserves m l (e.trans f) := fun x y z eq => hf _ _ _ (he x y z eq)

end Topology.LocalGroupChart
