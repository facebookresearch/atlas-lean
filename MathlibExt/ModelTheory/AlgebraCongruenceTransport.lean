/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.AlgebraCongruence

/-!
# Transporting algebra congruences along homomorphisms

Every congruence pulls back along a homomorphism. A congruence on the source descends
through a surjection when it identifies every pair with the same image. Pulling back the
image recovers that congruence, and surjectivity gives the converse recovery on the target.
-/

@[expose] public section

namespace FirstOrder.Language

open Structure

variable {L : Language} {A B : Type*} [L.Structure A] [L.Structure B]

/-- Pulling back an algebra congruence along a homomorphism gives an algebra congruence.
The homomorphism need not be surjective. -/
theorem Hom.isAlgebraCongruence_comap [L.IsFiniteTypeAlgebra A] [L.IsFiniteTypeAlgebra B]
    (φ : L.Hom A B) {s : B → B → Prop} (hs : IsAlgebraCongruence L B s) :
    IsAlgebraCongruence L A (fun a a' => s (φ a) (φ a')) := by
  have hsEquiv := @Equivalence.of_isEquiv B s hs.isEquiv
  refine ⟨IsEquiv.of_equivalence ⟨fun a => hsEquiv.refl (φ a),
    fun h => hsEquiv.symm h, fun h h' => hsEquiv.trans h h'⟩, ?_⟩
  intro n f x y hxy
  rw [φ.map_fun f x, φ.map_fun f y]
  exact hs.compatible f _ _ hxy

/-- The image relation holds when the target elements have related representatives. -/
def Hom.congruenceImage (φ : L.Hom A B) (r : A → A → Prop) (b b' : B) : Prop :=
  ∃ a a', φ a = b ∧ φ a' = b' ∧ r a a'

/-- For a congruence containing the kernel, the image relation tested at two image points
holds exactly when their chosen representatives are related. -/
theorem Hom.congruenceImage_apply_iff [L.IsFiniteTypeAlgebra A]
    (φ : L.Hom A B) {r : A → A → Prop} (hr : IsAlgebraCongruence L A r)
    (hker : ∀ ⦃a a' : A⦄, φ a = φ a' → r a a') (a a' : A) :
    φ.congruenceImage r (φ a) (φ a') ↔ r a a' := by
  have hrEquiv := @Equivalence.of_isEquiv A r hr.isEquiv
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    exact hrEquiv.trans (hker hx.symm) (hrEquiv.trans hxy (hker hy))
  · intro h
    exact ⟨a, a', rfl, rfl, h⟩

/-- A source congruence containing the kernel of a surjective homomorphism descends to
an algebra congruence on its target. -/
theorem Hom.isAlgebraCongruence_congruenceImage [L.IsFiniteTypeAlgebra A]
    [L.IsFiniteTypeAlgebra B] (φ : L.Hom A B) (hφ : Function.Surjective φ)
    {r : A → A → Prop} (hr : IsAlgebraCongruence L A r)
    (hker : ∀ ⦃a a' : A⦄, φ a = φ a' → r a a') :
    IsAlgebraCongruence L B (φ.congruenceImage r) := by
  have hrEquiv := @Equivalence.of_isEquiv A r hr.isEquiv
  refine ⟨IsEquiv.of_equivalence ⟨?_, ?_, ?_⟩, ?_⟩
  · intro b
    obtain ⟨a, rfl⟩ := hφ b
    exact ⟨a, a, rfl, rfl, hrEquiv.refl a⟩
  · rintro _ _ ⟨a, a', ha, ha', h⟩
    exact ⟨a', a, ha', ha, hrEquiv.symm h⟩
  · rintro _ _ _ ⟨a, a', ha, ha', h⟩ ⟨c, c', hc, hc', h'⟩
    exact ⟨a, c', ha, hc', hrEquiv.trans h (hrEquiv.trans (hker (ha'.trans hc.symm)) h')⟩
  · intro n f x y hxy
    let p (i : Fin n) : A := (hxy i).choose
    let q (i : Fin n) : A := (hxy i).choose_spec.choose
    have hp : (φ ∘ p) = x := funext fun i => (hxy i).choose_spec.choose_spec.1
    have hq : (φ ∘ q) = y := funext fun i => (hxy i).choose_spec.choose_spec.2.1
    have hpq (i : Fin n) : r (p i) (q i) := (hxy i).choose_spec.choose_spec.2.2
    exact ⟨funMap f p, funMap f q, by rw [φ.map_fun, hp], by rw [φ.map_fun, hq],
      hr.compatible f p q hpq⟩

/-- For a surjective homomorphism, taking the image of the pullback recovers the original
relation. No congruence properties are needed for this direction. -/
theorem Hom.congruenceImage_comap_iff (φ : L.Hom A B) (hφ : Function.Surjective φ)
    (s : B → B → Prop) (b b' : B) :
    φ.congruenceImage (fun a a' => s (φ a) (φ a')) b b' ↔ s b b' := by
  constructor
  · rintro ⟨a, a', ha, ha', h⟩
    rwa [ha, ha'] at h
  · intro h
    obtain ⟨a, rfl⟩ := hφ b
    obtain ⟨a', rfl⟩ := hφ b'
    exact ⟨a, a', rfl, rfl, h⟩

end FirstOrder.Language
