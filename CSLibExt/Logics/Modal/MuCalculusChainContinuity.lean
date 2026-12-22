/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Modal.MuCalculus

/-!
# Directed-union continuity of the diamond-and-least-fixed-point fragment

On any Kripke model, formulas built without box or greatest fixed points commute with
pointwise directed unions of variable environments. The conjunction case uses a common
upper index. In the least fixed-point case the union of the stage fixed points is itself
pre-fixed for the union environment.
-/

@[expose] public section

namespace Cslib.Modal.MuCalculus

universe u v z
variable {Atom : Type u} {World : Type v} {ι : Type z}

/-- The μ-calculus fragment that permits diamond and least fixed points but forbids
box and greatest fixed points. Negated atoms are allowed because valuations are fixed. -/
inductive MuFormula.DiamondLeast : MuFormula Atom → Prop
  | atom (a : Atom) : DiamondLeast (.atom a)
  | natom (a : Atom) : DiamondLeast (.natom a)
  | var (n : ℕ) : DiamondLeast (.var n)
  | bot : DiamondLeast .bot
  | top : DiamondLeast .top
  | and {φ ψ} : DiamondLeast φ → DiamondLeast ψ → DiamondLeast (.and φ ψ)
  | or {φ ψ} : DiamondLeast φ → DiamondLeast ψ → DiamondLeast (.or φ ψ)
  | dia {φ} : DiamondLeast φ → DiamondLeast (.dia φ)
  | mu {φ} : DiamondLeast φ → DiamondLeast (.mu φ)

/-- The pointwise union of a family of variable environments. -/
def unionEnv (env : ι → ℕ → World → Prop) (n : ℕ) (w : World) : Prop := ∃ i, env i n w

private theorem sat_unionEnv_forward [Preorder ι] [Nonempty ι]
    (M : KripkeModel World Atom) {φ : MuFormula Atom} (fragment : φ.DiamondLeast)
    (upper : ∀ i j : ι, ∃ k, i ≤ k ∧ j ≤ k) :
    ∀ (env : ι → ℕ → World → Prop),
      (∀ i j, i ≤ j → ∀ n, env i n ≤ env j n) → ∀ w,
      sat M (unionEnv env) φ w → ∃ i, sat M (env i) φ w := by
  induction fragment with
  | atom _ =>
    intro env _ w h
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i, h⟩
  | natom _ =>
    intro env _ w h
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i, h⟩
  | var _ => exact fun _ _ _ h => h
  | bot => exact fun _ _ _ h => False.elim h
  | top =>
    intro env _ w _
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨i, trivial⟩
  | @and φ ψ _ _ ihφ ihψ =>
    rintro env monotone w ⟨hφ, hψ⟩
    obtain ⟨i, hi⟩ := ihφ env monotone w hφ
    obtain ⟨j, hj⟩ := ihψ env monotone w hψ
    obtain ⟨k, hik, hjk⟩ := upper i j
    exact ⟨k, sat_mono_env M φ (monotone i k hik) w hi,
      sat_mono_env M ψ (monotone j k hjk) w hj⟩
  | or _ _ ihφ ihψ =>
    rintro env monotone w (hφ | hψ)
    · obtain ⟨i, hi⟩ := ihφ env monotone w hφ
      exact ⟨i, Or.inl hi⟩
    · obtain ⟨i, hi⟩ := ihψ env monotone w hψ
      exact ⟨i, Or.inr hi⟩
  | dia _ ih =>
    rintro env monotone w ⟨v, edge, hv⟩
    obtain ⟨i, hi⟩ := ih env monotone v hv
    exact ⟨i, v, edge, hi⟩
  | @mu φ _ ih =>
    intro env monotone w hw
    let stage (i : ι) := sat M (env i) (.mu φ)
    let lifted (i : ι) := extendEnv (env i) (stage i)
    let P (v : World) := ∃ i, stage i v
    have liftedMono (i j : ι) (hij : i ≤ j) (n : ℕ) : lifted i n ≤ lifted j n := by
      cases n with
      | zero => exact sat_mono_env M (.mu φ) (monotone i j hij)
      | succ n => exact monotone i j hij n
    have unionLift : unionEnv lifted = extendEnv (unionEnv env) P := by
      funext n
      cases n <;> rfl
    have prefixed : sat M (extendEnv (unionEnv env) P) φ ≤ P := by
      intro v hv
      rw [← unionLift] at hv
      obtain ⟨i, hi⟩ := ih lifted liftedMono v hv
      exact ⟨i, mu_pre_fixed M (env i) φ v hi⟩
    exact mu_induction M prefixed w hw

/-- Satisfaction in the diamond-and-least-fixed-point fragment commutes with the union of
any nonempty, directed, increasing family of environments. -/
theorem sat_unionEnv_iff_of_diamondLeast [Preorder ι] [Nonempty ι]
    (M : KripkeModel World Atom) {φ : MuFormula Atom} (fragment : φ.DiamondLeast)
    (env : ι → ℕ → World → Prop) (upper : ∀ i j : ι, ∃ k, i ≤ k ∧ j ≤ k)
    (monotone : ∀ i j, i ≤ j → ∀ n, env i n ≤ env j n) (w : World) :
    sat M (unionEnv env) φ w ↔ ∃ i, sat M (env i) φ w := by
  refine ⟨sat_unionEnv_forward M fragment upper env monotone w, ?_⟩
  rintro ⟨i, hi⟩
  exact sat_mono_env M φ (fun _ _ h => ⟨i, h⟩) w hi

end Cslib.Modal.MuCalculus
