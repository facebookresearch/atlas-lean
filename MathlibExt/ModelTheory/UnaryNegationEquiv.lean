/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.ModelTheory.UnaryNegationFragment

/-!
# Isomorphism invariance of unary-negation realization

A first-order structure isomorphism preserves realization when element and predicate
assignments are transported together. The semantics of a fixed-point application tests
all pre-fixed sets. The isomorphism transports these sets in both directions, without a
positivity assumption on the raw formula.
-/

public section

namespace UnaryNegation.Formula

open FirstOrder Set

variable {L : Language} {M N : Type*} [L.Structure M] [L.Structure N]

/-- If the assignments agree along a structure isomorphism, realization in the two
structures is equivalent, including for raw formulas containing fixed-point binders. -/
theorem realize_iff_of_equiv (e : L.Equiv M N) {p n : ℕ} (φ : Formula L p n) :
    ∀ (ρ : Fin p → Set M) (σ : Fin p → Set N) (v : Fin n → M) (w : Fin n → N),
      (∀ j a, a ∈ ρ j ↔ e a ∈ σ j) → (∀ i, e (v i) = w i) →
      (φ.Realize ρ v ↔ φ.Realize σ w) := by
  induction φ with
  | rel r xs =>
    intro ρ σ v w _ hv
    have hw : w ∘ xs = e ∘ (v ∘ xs) := funext fun i => (hv (xs i)).symm
    simpa only [Realize, hw] using (e.map_rel r (v ∘ xs)).symm
  | equal x y =>
    intro ρ σ v w _ hv
    simp only [Realize, ← hv x, ← hv y]
    exact ⟨congrArg e, fun h => e.toEquiv.injective h⟩
  | pred j x =>
    intro ρ σ v w hρ hv
    simpa only [Realize, hv x] using hρ j (v x)
  | conj φ ψ ihφ ihψ =>
    intro ρ σ v w hρ hv
    exact (ihφ ρ σ v w hρ hv).and (ihψ ρ σ v w hρ hv)
  | disj φ ψ ihφ ihψ =>
    intro ρ σ v w hρ hv
    exact (ihφ ρ σ v w hρ hv).or (ihψ ρ σ v w hρ hv)
  | @ex p n φ ih =>
    intro ρ σ v w hρ hv
    have extend (a : M) (b : N) (hab : e a = b) (i : Fin (n + 1)) :
        e ((Fin.snoc v a : Fin (n + 1) → M) i) = (Fin.snoc w b : Fin (n + 1) → N) i := by
      refine Fin.lastCases ?_ (fun k => ?_) i
      · simpa only [Fin.snoc_last] using hab
      · simpa only [Fin.snoc_castSucc] using hv k
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨e a, (ih ρ σ _ _ hρ (extend a (e a) rfl)).mp ha⟩
    · rintro ⟨b, hb⟩
      let a := e.toEquiv.symm b
      have hab : e a = b := e.toEquiv.apply_symm_apply b
      exact ⟨a, (ih ρ σ _ _ hρ (extend a b hab)).mpr hb⟩
  | neg φ ih =>
    intro ρ σ v w hρ hv
    exact not_congr (ih ρ σ v w hρ hv)
  | @lfp p n φ x ih =>
    intro ρ σ v w hρ hv
    have extend {S : Set M} {T : Set N} (hST : ∀ a : M, a ∈ S ↔ e a ∈ T)
        (j : Fin (p + 1)) (a : M) :
        a ∈ (Fin.snoc ρ S : Fin (p + 1) → Set M) j ↔
          e a ∈ (Fin.snoc σ T : Fin (p + 1) → Set N) j := by
      refine Fin.lastCases ?_ (fun k => ?_) j
      · simpa only [Fin.snoc_last] using hST a
      · simpa only [Fin.snoc_castSucc] using hρ k a
    constructor
    · intro h T hT
      let S : Set M := e ⁻¹' T
      have hST (a : M) : a ∈ S ↔ e a ∈ T := Iff.rfl
      have pre (a : M) : φ.Realize (Fin.snoc ρ S) (fun _ => a) → a ∈ S := by
        intro ha
        exact (hST a).mpr (hT (e a) ((ih _ _ _ _ (extend hST) (fun _ => rfl)).mp ha))
      rw [← hv x]
      exact (hST (v x)).mp (h S pre)
    · intro h S hS
      let T : Set N := e.toEquiv.symm ⁻¹' S
      have hST (a : M) : a ∈ S ↔ e a ∈ T := by
        change a ∈ S ↔ e.toEquiv.symm (e.toEquiv a) ∈ S
        rw [e.toEquiv.symm_apply_apply]
      have pre (b : N) : φ.Realize (Fin.snoc σ T) (fun _ => b) → b ∈ T := by
        intro hb
        let a := e.toEquiv.symm b
        have hab : e a = b := e.toEquiv.apply_symm_apply b
        have ha := (ih _ _ _ _ (extend hST) (fun _ => hab)).mpr hb
        rw [← hab]
        exact (hST a).mp (hS a ha)
      apply (hST (v x)).mpr
      rw [hv x]
      exact h T pre

/-- A structure isomorphism transports predicates by inverse preimage and elements by
composition. In particular, realization of a sentence is invariant under isomorphism. -/
theorem realize_iff_map_equiv (e : L.Equiv M N) {p n : ℕ} (φ : Formula L p n)
    (ρ : Fin p → Set M) (v : Fin n → M) :
    φ.Realize ρ v ↔ φ.Realize (fun j => e.toEquiv.symm ⁻¹' ρ j) (e ∘ v) := by
  apply realize_iff_of_equiv e φ ρ _ v _ _ (fun _ => rfl)
  intro j a
  change a ∈ ρ j ↔ e.toEquiv.symm (e.toEquiv a) ∈ ρ j
  rw [e.toEquiv.symm_apply_apply]

end UnaryNegation.Formula
