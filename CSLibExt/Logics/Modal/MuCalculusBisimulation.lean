/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.Bisimulation
public import CSLibExt.Logics.Modal.MuCalculus

/-!
# Bisimulation invariance of the modal μ-calculus

Bisimulation transfers truth between related worlds whenever the variable environments
transfer in the same direction. In the least fixed-point case, a target pre-fixed predicate
pulls back by universal quantification over related worlds. In the greatest fixed-point
case, a source post-fixed predicate pushes forward by existential quantification. No
functionality, totality, or surjectivity of the relation is required.
-/

@[expose] public section

namespace Cslib.Modal.Bisimulation

open MuCalculus

universe u v w
variable {Atom : Type u} {W : Type v} {V : Type w}
variable {M : KripkeModel W Atom} {N : KripkeModel V Atom} {R : W → V → Prop}

private theorem extendEnv_transfer {envM : ℕ → W → Prop} {envN : ℕ → V → Prop}
    {P : W → Prop} {Q : V → Prop}
    (outer : ∀ n x y, R x y → envM n x → envN n y)
    (bound : ∀ x y, R x y → P x → Q y) :
    ∀ n x y, R x y → extendEnv envM P n x → extendEnv envN Q n y := by
  intro n
  cases n with
  | zero => exact bound
  | succ n => exact outer n

/-- Transfer μ-calculus truth along the bisimulation and a one-sided implication of
free-variable environments at related worlds. -/
theorem sat_muCalculus_of_env_imp (h : Bisimulation M N R) (φ : MuFormula Atom) :
    ∀ (envM : ℕ → W → Prop) (envN : ℕ → V → Prop),
      (∀ n x y, R x y → envM n x → envN n y) →
      ∀ x y, R x y → sat M envM φ x → sat N envN φ y := by
  induction φ with
  | atom a => intro _ _ _ _ _ hr ha; exact (h.atom_iff hr a).mp ha
  | natom a => intro _ _ _ _ _ hr ha hn; exact ha ((h.atom_iff hr a).mpr hn)
  | var n => intro envM envN transfer x y hr hv; exact transfer n x y hr hv
  | bot => intro _ _ _ _ _ _ hf; exact hf
  | top => intro _ _ _ _ _ _ _; trivial
  | and _ _ ihφ ihψ =>
    rintro envM envN transfer x y hr ⟨hφ, hψ⟩
    exact ⟨ihφ envM envN transfer x y hr hφ, ihψ envM envN transfer x y hr hψ⟩
  | or _ _ ihφ ihψ =>
    rintro envM envN transfer x y hr (hφ | hψ)
    · exact Or.inl (ihφ envM envN transfer x y hr hφ)
    · exact Or.inr (ihψ envM envN transfer x y hr hψ)
  | box _ ih =>
    intro envM envN transfer x y hr hbox y' edge
    obtain ⟨x', sourceEdge, hr'⟩ := h.back hr edge
    exact ih envM envN transfer x' y' hr' (hbox x' sourceEdge)
  | dia _ ih =>
    rintro envM envN transfer x y hr ⟨x', edge, hx'⟩
    obtain ⟨y', targetEdge, hr'⟩ := h.forth hr edge
    exact ⟨y', targetEdge, ih envM envN transfer x' y' hr' hx'⟩
  | mu φ ih =>
    intro envM envN transfer x y hr source Q hQ
    let P (x' : W) := ∀ y', R x' y' → Q y'
    have extend := extendEnv_transfer transfer (fun x' y' rel (hp : P x') => hp y' rel)
    have hP (x' : W) (body : sat M (extendEnv envM P) φ x') : P x' := by
      intro y' rel
      exact hQ y' (ih _ _ extend x' y' rel body)
    exact source P hP y hr
  | nu φ ih =>
    rintro envM envN transfer x y hr ⟨P, hP, hx⟩
    let Q (y' : V) := ∃ x', R x' y' ∧ P x'
    have extend := extendEnv_transfer transfer (fun x' y' rel hp => show Q y' from ⟨x', rel, hp⟩)
    refine ⟨Q, ?_, ⟨x, hr, hx⟩⟩
    rintro y' ⟨x', rel, hp⟩
    exact ih _ _ extend x' y' rel (hP x' hp)

/-- Related worlds agree on every μ-calculus formula when the free-variable environments
agree at every related pair. -/
theorem sat_muCalculus_iff (h : Bisimulation M N R) (φ : MuFormula Atom)
    (envM : ℕ → W → Prop) (envN : ℕ → V → Prop)
    (agree : ∀ n x y, R x y → (envM n x ↔ envN n y)) {x : W} {y : V} (hr : R x y) :
    sat M envM φ x ↔ sat N envN φ y := by
  have reverse : Bisimulation N M (fun y' x' => R x' y') :=
    ⟨fun rel a => (h.atom_iff rel a).symm, h.back, h.forth⟩
  exact ⟨h.sat_muCalculus_of_env_imp φ envM envN (fun n x' y' rel => (agree n x' y' rel).mp) x y hr,
    reverse.sat_muCalculus_of_env_imp φ envN envM
      (fun n y' x' rel => (agree n x' y' rel).mpr) y x hr⟩

end Cslib.Modal.Bisimulation
