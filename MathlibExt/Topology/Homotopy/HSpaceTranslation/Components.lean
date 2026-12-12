/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Connected.PathConnected
public import Mathlib.Topology.Homotopy.HSpaces
public import Mathlib.Topology.Homotopy.Equiv
public import Mathlib.Topology.Homotopy.Path
import Mathlib.Tactic

/-!
# Associativity and multiplication on path components
-/

@[expose] public noncomputable section
open ContinuousMap
open scoped HSpaces
namespace HSpace.Translation
variable {X : Type*} [TopologicalSpace X] [HSpace X]

abbrev left (a : X) : C(X, X) := HSpace.hmul.comp ((ContinuousMap.const X a).prodMk (.id X))
abbrev right (a : X) : C(X, X) := HSpace.hmul.comp ((ContinuousMap.id X).prodMk (.const X a))

def bracketLeft (X : Type*) [TopologicalSpace X] [HSpace X] : C(X × X × X, X) :=
  ⟨fun p => (p.1⋀p.2.1)⋀p.2.2, HSpace.hmul.continuous.comp
    ((HSpace.hmul.continuous.comp
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
      (continuous_snd.comp continuous_snd))⟩
def bracketRight (X : Type*) [TopologicalSpace X] [HSpace X] : C(X × X × X, X) :=
  ⟨fun p => p.1⋀(p.2.1⋀p.2.2), HSpace.hmul.continuous.comp
    (continuous_fst.prodMk (HSpace.hmul.continuous.comp continuous_snd))⟩

/-- **Homotopy associativity uses a homotopy on the whole triple product.** The two maps
$(a,b,c)\mapsto (ab)c$ and $(a,b,c)\mapsto a(bc)$ must be homotopic through a jointly
continuous family. Pointwise paths without continuous dependence are not the hypothesis.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 3, printed p. 291, for the components of a homotopy-associative H-space. -/
def Associative (X : Type*) [TopologicalSpace X] [HSpace X] : Prop :=
  (bracketLeft X).Homotopic (bracketRight X)

lemma joined_mul {a b c d : X} (h : Joined a c) (k : Joined b d) : Joined (a⋀b) (c⋀d) :=
  (h.prod k).map HSpace.hmul.continuous

def componentMul : ZerothHomotopy X → ZerothHomotopy X → ZerothHomotopy X :=
  Quotient.map₂ (fun a b : X => a⋀b) (fun _ _ ha _ _ hb => joined_mul ha hb)

lemma mul_mk (a b : X) : componentMul (.mk a) (.mk b) = .mk (a⋀b) := rfl

lemma assoc_join (h : Associative X) (a b c : X) : Joined ((a⋀b)⋀c) (a⋀(b⋀c)) :=
  ⟨h.some.evalAt (a, b, c)⟩
lemma left_unit (a : X) : Joined (HSpace.e⋀a) a := ⟨HSpace.eHmul.toHomotopy.evalAt a⟩
lemma right_unit (a : X) : Joined (a⋀HSpace.e) a := ⟨HSpace.hmulE.toHomotopy.evalAt a⟩

/-- **Homotopy associativity makes the path components a monoid.** Multiplying two
components means multiplying representatives in the given order. The component of the
marked unit is the identity. These are algebraic laws on the set of components; no local
path connectedness or continuity of the multiplication on the quotient topology is required.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 3, printed p. 291, using the induced multiplication on path components. -/
@[instance_reducible] def componentMonoid (h : Associative X) : Monoid (ZerothHomotopy X) where
  mul := componentMul
  one := .mk HSpace.e
  mul_assoc := fun a b c => by
    induction a; induction b; induction c; exact Quotient.sound (assoc_join h ..)
  one_mul := fun a => by induction a; exact Quotient.sound (left_unit _)
  mul_one := fun a => by induction a; exact Quotient.sound (right_unit _)

/-- **Being grouplike asks for inverses of components, not an inverse map on points.**
For each path component there must be a component whose products with it, in both orders,
are the component of the unit. No choice of a continuous inversion operation on the space
is part of this condition.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.C, Exercise 3, printed p. 291, for the group hypothesis on path components. -/
def Grouplike (X : Type*) [TopologicalSpace X] [HSpace X] : Prop :=
  ∀ a : ZerothHomotopy X, ∃ b, componentMul a b = .mk HSpace.e ∧ componentMul b a = .mk HSpace.e

lemma inverse_points (h : Grouplike X) (a : X) : ∃ b : X,
    Joined (a⋀b) HSpace.e ∧ Joined (b⋀a) HSpace.e := by
  obtain ⟨c, h₁, h₂⟩ := h (.mk a); obtain ⟨b, rfl⟩ := ZerothHomotopy.mk_surjective c
  exact ⟨b, Quotient.exact h₁, Quotient.exact h₂⟩

lemma grouplike_iff_units (h : Associative X) : letI := componentMonoid h
    Grouplike X ↔ ∀ c : ZerothHomotopy X, IsUnit c := by
  let _ := componentMonoid h
  exact forall_congr' fun c => isUnit_iff_exists.symm

end HSpace.Translation
