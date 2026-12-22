/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.AlgebraCongruence

/-!
# Quotients of algebras by congruences

Each operation on quotient classes takes the class of the operation applied to representatives.
Compatibility with the congruence makes the answer independent of those representatives.
A homomorphism that identifies congruent elements factors uniquely through the quotient.
-/

@[expose] public section

namespace FirstOrder.Language.IsAlgebraCongruence

open Structure

variable {L : Language} {A B : Type*} [L.Structure A] [L.Structure B]
variable [hA : L.IsFiniteTypeAlgebra A] {r : A → A → Prop}

/-- The setoid of an algebra congruence. -/
def quotientSetoid (h : IsAlgebraCongruence L A r) : Setoid A :=
  ⟨r, @Equivalence.of_isEquiv A r h.isEquiv⟩

/-- The carrier of the quotient algebra. -/
abbrev QuotientType (h : IsAlgebraCongruence L A r) : Type _ :=
  Quotient h.quotientSetoid

/-- Operations on quotient classes, defined using a choice of representatives. The language
has no relation symbols. This structure is provided explicitly, not registered as an instance. -/
@[instance_reducible]
noncomputable def quotientStructure (h : IsAlgebraCongruence L A r) :
    L.Structure h.QuotientType where
  funMap f q := Quotient.mk h.quotientSetoid (funMap f (fun i => (q i).out))
  RelMap _ _ := False

/-- Evaluating an operation on classes of given elements yields the class of its value on those
elements, so the operation is independent of the representatives used by the definition. -/
theorem quotient_funMap_mk (h : IsAlgebraCongruence L A r) {n : ℕ}
    (f : L.Functions n) (x : Fin n → A) :
    @funMap L h.QuotientType h.quotientStructure n f (fun i => Quotient.mk _ (x i)) =
      Quotient.mk _ (funMap f x) := by
  apply Quotient.sound
  apply h.compatible
  intro i
  exact Quotient.exact (Quotient.out_eq (Quotient.mk h.quotientSetoid (x i)))

/-- The quotient has the same finite operation language and a nonempty carrier. -/
theorem quotient_isFiniteTypeAlgebra (h : IsAlgebraCongruence L A r) :
    @IsFiniteTypeAlgebra L h.QuotientType h.quotientStructure := by
  let _ : L.Structure h.QuotientType := h.quotientStructure
  obtain ⟨a⟩ := hA.nonempty
  exact ⟨hA.isAlgebraic, hA.finite_functions, ⟨Quotient.mk _ a⟩⟩

/-- The canonical projection is a homomorphism, including for nullary operations. -/
noncomputable def quotientProjection (h : IsAlgebraCongruence L A r) :
    @Hom L A h.QuotientType _ h.quotientStructure := by
  let _ : L.Structure h.QuotientType := h.quotientStructure
  exact
    { toFun := Quotient.mk h.quotientSetoid
      map_fun' f x := (h.quotient_funMap_mk f x).symm
      map_rel' {n} f _ _ := False.elim (@IsEmpty.false _ (hA.isAlgebraic n) f) }

/-- The canonical projection is onto. -/
theorem quotientProjection_surjective (h : IsAlgebraCongruence L A r) :
    Function.Surjective h.quotientProjection :=
  Quotient.mk_surjective

/-- Two representatives have equal images under the projection exactly when they are related. -/
theorem quotientProjection_eq_iff (h : IsAlgebraCongruence L A r) (a a' : A) :
    h.quotientProjection a = h.quotientProjection a' ↔ r a a' :=
  ⟨Quotient.exact, @Quotient.sound A h.quotientSetoid a a'⟩

/-- A homomorphism identifying congruent elements induces a homomorphism on quotient classes. -/
noncomputable def quotientLift (h : IsAlgebraCongruence L A r) (φ : L.Hom A B)
    (respects : ∀ a a', r a a' → φ a = φ a') :
    @Hom L h.QuotientType B h.quotientStructure _ := by
  let _ : L.Structure h.QuotientType := h.quotientStructure
  refine
    { toFun := Quotient.lift (fun a => φ a) respects
      map_fun' := ?_
      map_rel' := ?_ }
  · intro n f q
    change φ (funMap f (fun i => (q i).out)) =
      funMap f (fun i => Quotient.lift (fun a => φ a) respects (q i))
    rw [φ.map_fun]
    apply congrArg (funMap f)
    funext i
    exact congrArg (Quotient.lift (fun a => φ a) respects) (Quotient.out_eq (q i))
  · intro _ _ _ hrel
    exact False.elim hrel

/-- The induced homomorphism agrees with the original one on every representative. -/
theorem quotientLift_projection (h : IsAlgebraCongruence L A r) (φ : L.Hom A B)
    (respects : ∀ a a', r a a' → φ a = φ a') (a : A) :
    h.quotientLift φ respects (h.quotientProjection a) = φ a := rfl

/-- The induced homomorphism is unique among homomorphisms that agree on representatives. -/
theorem quotientLift_unique (h : IsAlgebraCongruence L A r) (φ : L.Hom A B)
    (respects : ∀ a a', r a a' → φ a = φ a')
    (g : @Hom L h.QuotientType B h.quotientStructure _)
    (hg : ∀ a, g (h.quotientProjection a) = φ a) : g = h.quotientLift φ respects := by
  let _ : L.Structure h.QuotientType := h.quotientStructure
  apply Hom.ext
  intro q
  obtain ⟨a, rfl⟩ := h.quotientProjection_surjective q
  exact (hg a).trans (h.quotientLift_projection φ respects a).symm

end FirstOrder.Language.IsAlgebraCongruence
