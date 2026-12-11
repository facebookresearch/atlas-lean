/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.ComputerScience.RefinementMappings
import CSLibExt.Foundations.Semantics.LTS.RefinementMapping

/-!
# Tests for refinement mappings proving implementation

A concrete lamp/toggle specification where the refinement mapping forgets the
internal toggle. The source machine first flips the toggle (a step the mapping
sends to stuttering) and then turns the lamp off (a step the mapping sends to a
genuine target step), so both cases of `R3` occur, and the target supplementary
property (every state lies in the mapping's range) is genuinely stutter
invariant. The test applies `Cslib.AbadiLamport.refinementMapping_implements`
to this instance and checks concrete behaviors and projections around it.
-/

namespace CSLibExtTest.ComputerScience.RefinementMappings

/-- Source state space: three of the four lamp/toggle pairs. -/
def states₁ : Set (Bool × Bool) := {(true, false), (true, true), (false, false)}

/-- Target state space: both lamp states with trivial internal state. -/
def states₂ : Set (Bool × Unit) := Set.univ

/-- Source state: lamp on, toggle off. -/
def c₁ : ↥states₁ := ⟨(true, false), by simp [states₁]⟩

/-- Source state: lamp on, toggle on. -/
def c₂ : ↥states₁ := ⟨(true, true), by simp [states₁]⟩

/-- Source state: lamp off, toggle off. -/
def c₃ : ↥states₁ := ⟨(false, false), by simp [states₁]⟩

/-- Target state: lamp on. -/
def d₁ : ↥states₂ := ⟨(true, ()), Set.mem_univ _⟩

/-- Target state: lamp off. -/
def d₂ : ↥states₂ := ⟨(false, ()), Set.mem_univ _⟩

/-- Source initial states: lamp on, toggle off. -/
def F₁ : Set ↥states₁ := {c₁}

/-- Target initial states: lamp on. -/
def F₂ : Set ↥states₂ := {d₁}

/-- Source next-state relation: flip the toggle, then turn the lamp off. -/
def N₁ : ↥states₁ → ↥states₁ → Prop := fun s t => (s = c₁ ∧ t = c₂) ∨ s = c₂ ∧ t = c₃

/-- Target next-state relation: turn the lamp off. -/
def N₂ : ↥states₂ → ↥states₂ → Prop := fun s t => s = d₁ ∧ t = d₂

/-- The refinement mapping forgets the internal toggle. -/
def f : ↥states₁ → ↥states₂ := fun s => ⟨(s.val.1, ()), Set.mem_univ _⟩

/-- Source supplementary property: every run. -/
def L₁ : Set (ℕ → ↥states₁) := ⊤

/-- Target supplementary property: every state lies in the mapping's range. -/
def L₂ : Set (ℕ → ↥states₂) := {τ | ∀ j, ∃ s, τ j = f s}

/-- The mapping preserves the visible lamp component (`R1`). -/
private theorem hR1 : ∀ s, (f s).val.1 = s.val.1 := fun _ => rfl

/-- The mapping sends the source initial state to the target one (`R2`). -/
private theorem hR2 : ∀ s, s ∈ F₁ → f s ∈ F₂ := by
  intro s hs
  simp only [F₁, Set.mem_singleton_iff] at hs
  subst hs
  rfl

/-- Each source step maps to a target step or to stuttering (`R3`). -/
private theorem hR3 : ∀ s t, N₁ s t → N₂ (f s) (f t) ∨ f s = f t := by
  intro s t h
  simp only [N₁] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact Or.inr rfl
  · exact Or.inl ⟨rfl, rfl⟩

/-- Every run is trivially stutter-invariant on the source side. -/
private theorem hL₁ : ∀ σ τ : ℕ → ↥states₁,
    Cslib.LTL.Word.StutterEquiv Eq ⟨σ⟩ ⟨τ⟩ → (σ ∈ L₁ ↔ τ ∈ L₁) := by
  intro σ τ _
  simp [L₁]

/-- The range property is stutter-invariant: equivalent runs visit the same states. -/
private theorem hL₂ : ∀ σ τ : ℕ → ↥states₂,
    Cslib.LTL.Word.StutterEquiv Eq ⟨σ⟩ ⟨τ⟩ → (σ ∈ L₂ ↔ τ ∈ L₂) := by
  intro σ τ h
  obtain ⟨A, cu, cv, hcu0, hcv0, hcu, hcv, hu, hv⟩ := h
  have hcu_lt : ∀ k, cu k < cu (k + 1) := fun k => hcu (by omega)
  have hcv_lt : ∀ k, cv k < cv (k + 1) := fun k => hcv (by omega)
  have mem_of_mem : ∀ j, ∃ i, τ j = σ i := by
    intro j
    obtain ⟨k, hkj, hjk⟩ := Cslib.LTL.Word.stutter_exists_block cv hcv0 hcv j
    refine ⟨cu k, ?_⟩
    have hA : A k (σ (cu k)) :=
      (hu k (cu k) le_rfl (hcu_lt k) (σ (cu k))).mp rfl
    exact (hv k j hkj hjk (σ (cu k))).mpr hA
  have mem_of_mem' : ∀ i, ∃ j, σ i = τ j := by
    intro i
    obtain ⟨k, hki, hik⟩ := Cslib.LTL.Word.stutter_exists_block cu hcu0 hcu i
    refine ⟨cv k, ?_⟩
    have hA : A k (τ (cv k)) :=
      (hv k (cv k) le_rfl (hcv_lt k) (τ (cv k))).mp rfl
    exact (hu k i hki hik (τ (cv k))).mpr hA
  show (∀ i, ∃ s, σ i = f s) ↔ (∀ j, ∃ s, τ j = f s)
  constructor
  · intro hσ j
    obtain ⟨i, hi⟩ := mem_of_mem j
    obtain ⟨s, hs⟩ := hσ i
    exact ⟨s, hi.trans hs⟩
  · intro hτ i
    obtain ⟨j, hj⟩ := mem_of_mem' i
    obtain ⟨s, hs⟩ := hτ j
    exact ⟨s, hj.trans hs⟩

/-- Mapped runs lie in the mapping's range by construction (`R4`). -/
private theorem hR4 : ∀ σ,
    σ ∈ Cslib.AbadiLamport.specificationProperty states₁ F₁ N₁ L₁ → (f ∘ σ) ∈ L₂ := by
  intro σ _
  show ∀ j, ∃ s, (f ∘ σ) j = f s
  exact fun j => ⟨σ j, rfl⟩

/-- The constant source run at `c₁`. -/
private def σ₁ : ℕ → ↥states₁ := fun _ => c₁

/-- The source run that flips the toggle, turns the lamp off, then stutters. -/
private def σ₃ : ℕ → ↥states₁
  | 0 => c₁
  | 1 => c₂
  | Nat.succ (Nat.succ _) => c₃

/-- The constant run is a behavior of the source machine. -/
private theorem hσ₁beh : Cslib.LTS.MachineBehavior N₁ F₁ ⟨σ₁⟩ :=
  ⟨rfl, fun _ => Or.inr rfl⟩

/-- The two-step run is a behavior of the source machine. -/
private theorem hσ₃beh : Cslib.LTS.MachineBehavior N₁ F₁ ⟨σ₃⟩ := by
  refine ⟨?_, fun i => ?_⟩
  · rfl
  · cases i with
    | zero => exact Or.inl (Or.inl ⟨rfl, rfl⟩)
    | succ i =>
        cases i with
        | zero => exact Or.inl (Or.inr ⟨rfl, rfl⟩)
        | succ n => exact Or.inr rfl

/-- The constant run projects to the constantly-on visible behavior. -/
private theorem hσ₁proj :
    Cslib.LTL.Word.StutterEquiv Eq ⟨fun i => (σ₁ i).val.1⟩ ⟨fun _ => true⟩ := by
  have hfun : (fun i => (σ₁ i).val.1) = (fun _ => true) := rfl
  rw [hfun]
  exact Cslib.LTL.Word.stutterEquiv_refl _ _

/-- The mapped constant run satisfies the target supplementary property. -/
private theorem hmapσ₁ : (f ∘ σ₁) ∈ L₂ := by
  show ∀ j, ∃ s, (f ∘ σ₁) j = f s
  exact fun j => ⟨σ₁ j, rfl⟩

/-- The source visibly implements the target on this instance. -/
theorem lamp_implements :
    Cslib.AbadiLamport.visibleProperty states₁ F₁ N₁ L₁ ⊆
      Cslib.AbadiLamport.visibleProperty states₂ F₂ N₂ L₂ :=
  Cslib.AbadiLamport.refinementMapping_implements
    states₁ states₂ F₁ F₂ N₁ N₂ L₁ L₂ f hL₁ hL₂ hR1 hR2 hR3 hR4

end CSLibExtTest.ComputerScience.RefinementMappings
