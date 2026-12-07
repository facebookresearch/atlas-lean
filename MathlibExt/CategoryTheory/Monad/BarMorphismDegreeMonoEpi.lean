/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monad.BarMorphismSplitEpi

/-! Over types, an evaluated bar component detects injectivity. It detects surjectivity
unless every algebra carrier is a subsingleton, in which case every algebra map is epic. -/

@[expose] public section

open CategoryTheory

namespace CategoryTheory.Monad

universe u

variable {T : Monad (Type u)} {A B : T.Algebra}

private theorem degree_eq_free_map (φ : A ⟶ B) (n : ℕ) :
    emHomDegree φ n = T.free.map ((monadPow T n).map φ.f) := by
  change ((emHom φ).left.app (Opposite.op (SimplexCategory.mk n))).app
    (Discrete.mk PUnit.unit) = _
  rw [emHom_left, twoSidedBarHom_app_app_op_mk]
  change T.free.map ((monadPow T n).map φ.f) ≫ 𝟙 _ = _
  exact Category.comp_id _

private theorem mono_carrier (φ : A ⟶ B) [Mono φ] : Mono φ.f where
  right_cancellation {X} h k eq := by
    apply (T.adj.homEquiv X A).symm.injective
    apply (cancel_mono φ).mp
    change (T.adj.homEquiv X A).symm h ≫ φ = (T.adj.homEquiv X A).symm k ≫ φ
    rw [← T.adj.homEquiv_naturality_right_symm, ← T.adj.homEquiv_naturality_right_symm]
    exact congrArg (T.adj.homEquiv X B).symm eq

private theorem injective_map_iff (φ : A ⟶ B) :
    Function.Injective (T.map φ.f) ↔ Function.Injective φ.f := by
  constructor
  · intro h x y eq
    have nat (z : A.A) : T.map φ.f (T.η.app A.A z) = T.η.app B.A (φ.f z) :=
      ConcreteCategory.congr_hom (T.η.naturality φ.f).symm z
    have same : T.η.app A.A x = T.η.app A.A y := h ((nat x).trans (eq ▸ (nat y).symm))
    exact (ConcreteCategory.congr_hom A.unit x).symm.trans
      ((congrArg (fun z : T.obj A.A ↦ A.a z) same).trans (ConcreteCategory.congr_hom A.unit y))
  · classical
    intro h
    by_cases hn : Nonempty A.A
    · let _ := hn
      obtain ⟨r, hr⟩ := h.hasLeftInverse
      let retraction : B.A ⟶ A.A := ↾r
      have eq : φ.f ≫ retraction = 𝟙 A.A := by ext z; exact hr z
      have mapped := congrArg (T : Type u ⥤ Type u).map eq
      rw [Functor.map_comp, Functor.map_id] at mapped
      exact fun x y e ↦ (ConcreteCategory.congr_hom mapped x).symm.trans
        ((congrArg (fun z : T.obj B.A ↦ T.map retraction z) e).trans
          (ConcreteCategory.congr_hom mapped y))
    · intro x
      exact (hn ⟨A.a x⟩).elim

private theorem surjective_carrier_of_map (φ : A ⟶ B) (h : Function.Surjective (T.map φ.f)) :
    Function.Surjective φ.f := by
  intro y
  obtain ⟨x, hx⟩ := h (T.η.app B.A y)
  refine ⟨A.a x, ?_⟩
  exact (ConcreteCategory.congr_hom φ.h x).symm.trans
    ((congrArg (fun z : T.obj B.A ↦ B.a z) hx).trans (ConcreteCategory.congr_hom B.unit y))

private theorem injective_degree_carrier_iff (φ : A ⟶ B) (n : ℕ) :
    Function.Injective (T.map ((monadPow T n).map φ.f)) ↔ Function.Injective φ.f := by
  induction n generalizing A B with
  | zero => exact injective_map_iff φ
  | succ n ih => exact (ih (T.free.map φ.f)).trans (injective_map_iff φ)

private theorem surjective_carrier_of_pow (φ : A ⟶ B) (n : ℕ)
    (h : Function.Surjective ((monadPow T n).map φ.f)) : Function.Surjective φ.f := by
  induction n generalizing A B with
  | zero => exact h
  | succ n ih => exact surjective_carrier_of_map φ (ih (T.free.map φ.f) h)

private theorem surjective_of_epi_free_map {X Y : Type u} (f : X ⟶ Y)
    [Epi (T.free.map f)] (D : T.Algebra) [Nontrivial D.A] : Function.Surjective f := by
  classical
  intro y
  by_contra missing
  obtain ⟨p, q, hpq⟩ := exists_pair_ne D.A
  let h : Y ⟶ D.A := ↾fun _ ↦ p
  let k : Y ⟶ D.A := ↾fun z ↦ if z = y then q else p
  have ec : f ≫ h = f ≫ k := by
    ext x
    have hx : f x ≠ y := fun e ↦ missing ⟨x, e⟩
    change p = (if f x = y then q else p)
    rw [ite_eq_right hx]
  have eq : (T.adj.homEquiv Y D).symm h = (T.adj.homEquiv Y D).symm k := by
    apply (cancel_epi (T.free.map f)).mp
    rw [← T.adj.homEquiv_naturality_left_symm, ← T.adj.homEquiv_naturality_left_symm]
    exact congrArg (T.adj.homEquiv X D).symm ec
  have point := ConcreteCategory.congr_hom ((T.adj.homEquiv Y D).symm.injective eq) y
  change p = (if y = y then q else p) at point
  rw [ite_eq_left rfl] at point
  exact hpq point

/-- The actual evaluated bar morphism in any degree is monic exactly when the original
algebra morphism is injective on its carrier. -/
theorem mono_emHomDegree_iff_injective (φ : A ⟶ B) (n : ℕ) :
    Mono (emHomDegree φ n) ↔ Function.Injective φ.f := by
  rw [degree_eq_free_map]
  let g := T.free.map ((monadPow T n).map φ.f)
  change Mono g ↔ Function.Injective φ.f
  have hf : Function.Injective g.f ↔ Function.Injective φ.f := injective_degree_carrier_iff φ n
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · let _ := h
    exact hf.mp ((mono_iff_injective _).mp (mono_carrier g))
  · let _ : Mono g.f := (mono_iff_injective _).mpr (hf.mpr h)
    exact algebra_mono_of_mono T g

/-- The actual evaluated bar morphism in any degree is epic exactly when the original carrier
map is surjective or all algebras for the monad have subsingleton carriers. -/
theorem epi_emHomDegree_iff_surjective_or_subsingleton (φ : A ⟶ B) (n : ℕ) :
    Epi (emHomDegree φ n) ↔ Function.Surjective φ.f ∨ ∀ D : T.Algebra, Subsingleton D.A := by
  classical
  constructor
  · intro h
    by_cases hs : ∀ D : T.Algebra, Subsingleton D.A
    · exact Or.inr hs
    · push Not at hs
      obtain ⟨D, hD⟩ := hs
      let _ : Nontrivial D.A := hD
      rw [degree_eq_free_map] at h
      let _ : Epi (T.free.map ((monadPow T n).map φ.f)) := h
      exact Or.inl (surjective_carrier_of_pow φ n (surjective_of_epi_free_map _ D))
  · rintro (h | h)
    · let s := ((isSplitEpi_iff_surjective φ.f).mpr h).exists_splitEpi.some
      let _ := IsSplitEpi.mk' (emHomDegreeSplitEpi φ s.section_ s.id n)
      infer_instance
    · exact ⟨fun {D} p q _ ↦ Algebra.Hom.ext (by
        ext x
        exact (h D).elim _ _)⟩

end CategoryTheory.Monad
