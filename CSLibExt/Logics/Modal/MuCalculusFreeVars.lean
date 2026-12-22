/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.MuCalculus
public import Mathlib.Data.Finset.Image

/-!
# Free-variable locality of the modal μ-calculus

A formula only inspects the environment at its free de Bruijn indices. Crossing a fixed-point
binder removes index zero and lowers the remaining indices. This applies to least and greatest
fixed points, including nested binders; no finiteness of the model is needed.
-/

@[expose] public section

namespace Cslib.Modal.MuCalculus

/-- The free de Bruijn indices at the outside of the formula. A binder binds zero and
subtracts one from every surviving index. -/
def MuFormula.freeVars {Atom : Type*} : MuFormula Atom → Finset ℕ
  | .atom _ | .natom _ | .bot | .top => ∅
  | .var n => {n}
  | .and φ ψ | .or φ ψ => φ.freeVars ∪ ψ.freeVars
  | .box φ | .dia φ => φ.freeVars
  | .mu φ | .nu φ => (φ.freeVars.erase 0).image Nat.pred

private theorem mem_lowered {s : Finset ℕ} {n : ℕ} :
    n ∈ (s.erase 0).image Nat.pred ↔ n + 1 ∈ s := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨k, hk, he⟩
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hk
    cases k with
    | zero => exact (hne rfl).elim
    | succ k =>
      change k = n at he
      subst k
      exact hm
  · intro h
    exact ⟨n + 1, Finset.mem_erase.mpr ⟨Nat.succ_ne_zero n, h⟩, rfl⟩

/-- An outside index is free under a least binder exactly when its successor is free in
the binder body. -/
theorem MuFormula.mem_freeVars_mu {Atom : Type*} (φ : MuFormula Atom) (n : ℕ) :
    n ∈ (MuFormula.mu φ).freeVars ↔ n + 1 ∈ φ.freeVars := mem_lowered

/-- The greatest binder shifts free indices in the same way as the least binder. -/
theorem MuFormula.mem_freeVars_nu {Atom : Type*} (φ : MuFormula Atom) (n : ℕ) :
    n ∈ (MuFormula.nu φ).freeVars ↔ n + 1 ∈ φ.freeVars := mem_lowered

private theorem orderedExtend {W Atom : Type*} {φ : MuFormula Atom}
    {env env' : ℕ → W → Prop}
    (h : ∀ n ∈ (φ.freeVars.erase 0).image Nat.pred, env n ≤ env' n) (S : W → Prop) :
    ∀ n ∈ φ.freeVars, extendEnv env S n ≤ extendEnv env' S n := by
  intro n hn
  cases n with
  | zero => exact le_rfl
  | succ n => exact h n (mem_lowered.mpr hn)

/-- Enlarging predicates only on the free indices suffices to enlarge satisfaction. -/
theorem sat_mono_env_of_freeVars {W Atom : Type*} (M : KripkeModel W Atom) (φ : MuFormula Atom)
    {env env' : ℕ → W → Prop} (h : ∀ n ∈ φ.freeVars, env n ≤ env' n) :
    sat M env φ ≤ sat M env' φ := by
  induction φ generalizing env env' with
  | atom _ => exact fun _ hw => hw
  | natom _ => exact fun _ hw => hw
  | var n => exact h n (Finset.mem_singleton_self n)
  | bot => exact fun _ hw => hw
  | top => exact fun _ hw => hw
  | and φ ψ ihφ ihψ =>
    intro w hw
    exact ⟨ihφ (fun n hn => h n (Finset.mem_union_left _ hn)) w hw.1,
      ihψ (fun n hn => h n (Finset.mem_union_right _ hn)) w hw.2⟩
  | or φ ψ ihφ ihψ =>
    intro w hw
    exact hw.imp (ihφ (fun n hn => h n (Finset.mem_union_left _ hn)) w)
      (ihψ (fun n hn => h n (Finset.mem_union_right _ hn)) w)
  | box φ ih =>
    intro w hw v hv
    exact ih h v (hw v hv)
  | dia φ ih =>
    rintro w ⟨v, hv, hs⟩
    exact ⟨v, hv, ih h v hs⟩
  | mu φ ih =>
    intro w hw S hS
    exact hw S fun v hv => hS v (ih (orderedExtend (φ := φ) h S) v hv)
  | nu φ ih =>
    rintro w ⟨S, hS, hw⟩
    exact ⟨S, fun v hv => ih (orderedExtend (φ := φ) h S) v (hS v hv), hw⟩

/-- Environments agreeing at the free indices give identical satisfaction predicates. -/
theorem sat_eq_of_eqOn_freeVars {W Atom : Type*} (M : KripkeModel W Atom) (φ : MuFormula Atom)
    {env env' : ℕ → W → Prop} (agree : ∀ n ∈ φ.freeVars, env n = env' n) :
    sat M env φ = sat M env' φ :=
  le_antisymm (sat_mono_env_of_freeVars M φ fun n hn => (agree n hn).le)
    (sat_mono_env_of_freeVars M φ fun n hn => (agree n hn).ge)

/-- A formula with no free indices is independent of the environment. -/
theorem sat_eq_of_freeVars_empty {W Atom : Type*} (M : KripkeModel W Atom) (φ : MuFormula Atom)
    (h : φ.freeVars = ∅) (env env' : ℕ → W → Prop) : sat M env φ = sat M env' φ := by
  apply sat_eq_of_eqOn_freeVars M φ
  intro n hn
  simp [h] at hn

end Cslib.Modal.MuCalculus
