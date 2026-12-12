/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.HSpaceTranslation.Components
import Mathlib.Tactic

/-!
# Translation homotopies and inverse components
-/

@[expose] public noncomputable section
open ContinuousMap
open scoped HSpaces
namespace HSpace.Translation
variable {X : Type*} [TopologicalSpace X] [HSpace X]

lemma left_path {a b : X} (p : Path a b) : (left a).Homotopic (left b) :=
  ⟨{ toFun := fun t => p t.1⋀t.2
     continuous_toFun := HSpace.hmul.continuous.comp
       ((p.continuous.comp continuous_fst).prodMk continuous_snd)
     map_zero_left := fun x => congrArg (·⋀x) p.source
     map_one_left := fun x => congrArg (·⋀x) p.target }⟩
lemma right_path {a b : X} (p : Path a b) : (right a).Homotopic (right b) :=
  ⟨{ toFun := fun t => t.2⋀p t.1
     continuous_toFun := HSpace.hmul.continuous.comp
       (continuous_snd.prodMk (p.continuous.comp continuous_fst))
     map_zero_left := fun x => congrArg (x⋀·) p.source
     map_one_left := fun x => congrArg (x⋀·) p.target }⟩

/-- **Left translations are homotopic exactly for points in the same path component.**
Multiplying on the left by a path of parameters gives a homotopy of translations.
Conversely, evaluation of any such homotopy at the unit detects the parameter's path
component.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 3, printed p. 291, for equivalence of components. The translation criterion
is derived here. -/
lemma left_class (a b : X) : (left a).Homotopic (left b) ↔ Joined a b :=
  ⟨fun h => (right_unit a).symm.trans ((Joined.trans ⟨h.some.evalAt HSpace.e⟩ (right_unit b))),
    fun h => left_path h.somePath⟩
lemma right_class (a b : X) : (right a).Homotopic (right b) ↔ Joined a b :=
  ⟨fun h => (left_unit a).symm.trans ((Joined.trans ⟨h.some.evalAt HSpace.e⟩ (left_unit b))),
    fun h => right_path h.somePath⟩

lemma left_comp (h : Associative X) (a b : X) :
    ((left a).comp (left b)).Homotopic (left (a⋀b)) := by
  let s : C(X, X × X × X) :=
    (ContinuousMap.const X a).prodMk ((ContinuousMap.const X b).prodMk (.id X))
  exact ⟨h.some.symm.compContinuousMap s⟩
lemma right_comp (h : Associative X) (a b : X) :
    ((right b).comp (right a)).Homotopic (right (a⋀b)) := by
  let s : C(X, X × X × X) := (ContinuousMap.id X).prodMk (.const X (a, b))
  exact ⟨h.some.compContinuousMap s⟩

lemma left_cancel (h : Associative X) {a b : X} (p : Joined (a⋀b) HSpace.e) :
    ((left a).comp (left b)).Homotopic (.id X) :=
  (left_comp h a b).trans ((left_path p.somePath).trans ⟨HSpace.eHmul.toHomotopy⟩)
lemma right_cancel (h : Associative X) {a b : X} (p : Joined (a⋀b) HSpace.e) :
    ((right b).comp (right a)).Homotopic (.id X) :=
  (right_comp h a b).trans ((right_path p.somePath).trans ⟨HSpace.hmulE.toHomotopy⟩)

/-- **A representative of an inverse component gives a homotopy inverse to left translation.**
If $ab$ and $ba$ are both joined to the unit, left multiplication by $a$ is a homotopy
equivalence of the whole H-space with inverse left multiplication by $b$. The multiplication
need only be associative up to homotopy; the inverse representative is a single point.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 3, printed p. 291, for equivalence of the path components. The marked whole-space
translations are derived here. -/
def leftEquiv (h : Associative X) (a b : X) (p : Joined (a⋀b) HSpace.e)
    (q : Joined (b⋀a) HSpace.e) : X ≃ₕ X where
  toFun := left a
  invFun := left b
  left_inv := left_cancel h q
  right_inv := left_cancel h p

def rightEquiv (h : Associative X) (a b : X) (p : Joined (a⋀b) HSpace.e)
    (q : Joined (b⋀a) HSpace.e) : X ≃ₕ X where
  toFun := right a
  invFun := right b
  left_inv := right_cancel h p
  right_inv := right_cancel h q

end HSpace.Translation
