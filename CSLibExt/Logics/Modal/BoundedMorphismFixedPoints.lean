/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.MuCalculus

/-!
# Bounded morphisms preserve modal fixed-point formulas

Pull back every free-variable predicate along the world map. Satisfaction then agrees at
paired worlds, even under nested least and greatest fixed-point binders. In the least
fixed-point case, a source pre-fixed predicate induces a target predicate by requiring it
at every point of a fiber. The greatest fixed-point case uses existence in the fiber.
-/

@[expose] public section

namespace Cslib.Modal.MuCalculus

variable {W V Atom : Type*} {M : KripkeModel W Atom} {N : KripkeModel V Atom}

private theorem extendEnv_pullback (f : W → V) (env : ℕ → V → Prop) (S : V → Prop) :
    extendEnv (fun n w => env n (f w)) (fun w => S (f w)) =
      fun n w => extendEnv env S n (f w) := by
  funext n w
  cases n <;> rfl

/-- For a bounded morphism, every modal μ-calculus formula has the same truth value at a
source world and its image, with each free variable interpreted by preimage in the source. -/
theorem sat_iff_of_boundedMorphism (f : BoundedMorphism M N) (φ : MuFormula Atom)
    (env : ℕ → V → Prop) (w : W) :
    sat M (fun n x => env n (f x)) φ w ↔ sat N env φ (f w) := by
  induction φ generalizing env w with
  | atom a => exact f.atom_iff w a
  | natom a => exact not_congr (f.atom_iff w a)
  | var _ => rfl
  | bot => rfl
  | top => rfl
  | and φ ψ ihφ ihψ => exact and_congr (ihφ env w) (ihψ env w)
  | or φ ψ ihφ ihψ => exact or_congr (ihφ env w) (ihψ env w)
  | box φ ih =>
    simp only [sat_box]
    constructor
    · intro h v hstep
      obtain ⟨x, hx, rfl⟩ := f.back hstep
      exact (ih env x).mp (h x hx)
    · intro h x hx
      exact (ih env x).mpr (h (f x) (f.forth hx))
  | dia φ ih =>
    simp only [sat_dia]
    constructor
    · rintro ⟨x, hx, hs⟩
      exact ⟨f x, f.forth hx, (ih env x).mp hs⟩
    · rintro ⟨v, hstep, hs⟩
      obtain ⟨x, hx, rfl⟩ := f.back hstep
      exact ⟨x, hx, (ih env x).mpr hs⟩
  | mu φ ih =>
    simp only [sat_mu]
    have comm (S : V → Prop) (x : W) :
        sat M (extendEnv (fun n y => env n (f y)) (fun y => S (f y))) φ x ↔
          sat N (extendEnv env S) φ (f x) := by
      rw [extendEnv_pullback]
      exact ih (extendEnv env S) x
    constructor
    · intro h S hS
      exact h (fun x => S (f x)) (fun x hx => hS (f x) ((comm S x).mp hx))
    · intro h P hP
      let S (v : V) : Prop := ∀ x : W, f x = v → P x
      have descend (x : W) : S (f x) → P x := fun hx => hx x rfl
      have hS (v : V) (hv : sat N (extendEnv env S) φ v) : S v := by
        intro x e
        subst v
        exact hP x (sat_mono_extend M descend φ x ((comm S x).mpr hv))
      exact descend w (h S hS)
  | nu φ ih =>
    simp only [sat_nu]
    have comm (S : V → Prop) (x : W) :
        sat M (extendEnv (fun n y => env n (f y)) (fun y => S (f y))) φ x ↔
          sat N (extendEnv env S) φ (f x) := by
      rw [extendEnv_pullback]
      exact ih (extendEnv env S) x
    constructor
    · rintro ⟨P, hP, hw⟩
      let S (v : V) : Prop := ∃ x : W, f x = v ∧ P x
      have ascend (x : W) : P x → S (f x) := fun hx => ⟨x, rfl, hx⟩
      refine ⟨S, ?_, ascend w hw⟩
      rintro _ ⟨x, rfl, hx⟩
      exact (comm S x).mp (sat_mono_extend M ascend φ x (hP x hx))
    · rintro ⟨S, hS, hw⟩
      exact ⟨fun x => S (f x), fun x hx => (comm S x).mpr (hS (f x) hx), hw⟩

/-- Surjectivity upgrades pointwise transport to equivalence of truth at all worlds,
under the given target environment and its pullback. -/
theorem sat_everywhere_iff_of_surjective (f : BoundedMorphism M N)
    (onto : Function.Surjective f) (φ : MuFormula Atom) (env : ℕ → V → Prop) :
    (∀ w, sat M (fun n x => env n (f x)) φ w) ↔ ∀ v, sat N env φ v := by
  constructor
  · intro h v
    obtain ⟨w, rfl⟩ := onto v
    exact (sat_iff_of_boundedMorphism f φ env w).mp (h w)
  · intro h w
    exact (sat_iff_of_boundedMorphism f φ env w).mpr (h (f w))

end Cslib.Modal.MuCalculus
