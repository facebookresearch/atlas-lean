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
genuine target step), so both cases of `R3` occur, and both supplementary
properties say the lamp is eventually off, which rules out runs that stay on
and is stutter invariant since equivalent runs visit the same states. The test
applies `Cslib.AbadiLamport.refinementMapping_implements` to this instance and
shows the visible projection of the two-step run is admitted by the source
specification, hence by the target one.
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

/-- Source supplementary property: eventually the lamp is off. -/
def L₁ : Set (ℕ → ↥states₁) := {σ | ∃ i, σ i = c₃}

/-- Target supplementary property: eventually the lamp is off. -/
def L₂ : Set (ℕ → ↥states₂) := {τ | ∃ j, τ j = d₂}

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

/-- Stutter-equivalent runs visit the same states, in both directions. -/
private theorem stutterEquiv_same_states {S : Type*} (σ τ : ℕ → S)
    (h : Cslib.LTL.Word.StutterEquiv Eq ⟨σ⟩ ⟨τ⟩) :
    (∀ j, ∃ i, τ j = σ i) ∧ ∀ i, ∃ j, σ i = τ j := by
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
  exact ⟨mem_of_mem, mem_of_mem'⟩

/-- The source supplementary property is stutter-invariant: equivalent runs visit the same
states. -/
private theorem hL₁ : ∀ σ τ : ℕ → ↥states₁,
    Cslib.LTL.Word.StutterEquiv Eq ⟨σ⟩ ⟨τ⟩ → (σ ∈ L₁ ↔ τ ∈ L₁) := by
  intro σ τ h
  obtain ⟨hmem, hmem'⟩ := stutterEquiv_same_states σ τ h
  change (∃ i, σ i = c₃) ↔ (∃ j, τ j = c₃)
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := hmem' i
    exact ⟨j, hj.symm.trans hi⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := hmem j
    exact ⟨i, hi.symm.trans hj⟩

/-- The target supplementary property is stutter-invariant: equivalent runs visit the same
states. -/
private theorem hL₂ : ∀ σ τ : ℕ → ↥states₂,
    Cslib.LTL.Word.StutterEquiv Eq ⟨σ⟩ ⟨τ⟩ → (σ ∈ L₂ ↔ τ ∈ L₂) := by
  intro σ τ h
  obtain ⟨hmem, hmem'⟩ := stutterEquiv_same_states σ τ h
  change (∃ i, σ i = d₂) ↔ (∃ j, τ j = d₂)
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := hmem' i
    exact ⟨j, hj.symm.trans hi⟩
  · rintro ⟨j, hj⟩
    obtain ⟨i, hi⟩ := hmem j
    exact ⟨i, hi.symm.trans hj⟩

/-- Mapped runs eventually turn the lamp off (`R4`): source runs in `L₁` reach `c₃`,
which the mapping sends to `d₂`. -/
private theorem hR4 : ∀ σ,
    σ ∈ Cslib.AbadiLamport.specificationProperty states₁ F₁ N₁ L₁ → (f ∘ σ) ∈ L₂ := by
  intro σ hσ
  rw [Cslib.AbadiLamport.mem_specificationProperty_iff] at hσ
  obtain ⟨i, hi⟩ := hσ.2
  change ∃ j, (f ∘ σ) j = d₂
  exact ⟨i, by rw [Function.comp_apply, hi]; rfl⟩

/-- The source run that flips the toggle, turns the lamp off, then stutters. -/
private def σ₃ : ℕ → ↥states₁
  | 0 => c₁
  | 1 => c₂
  | Nat.succ (Nat.succ _) => c₃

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

/-- The two-step run reaches `c₃`, so it lies in the source supplementary property. -/
private theorem hσ₃L₁ : σ₃ ∈ L₁ := by
  change ∃ i, σ₃ i = c₃
  exact ⟨2, rfl⟩

/-- The visible projection of the two-step run (on, on, off, off, …) is admitted by the
source specification. -/
private theorem hσ₃vis : (fun i => (σ₃ i).val.1) ∈
    Cslib.AbadiLamport.visibleProperty states₁ F₁ N₁ L₁ := by
  rw [Cslib.AbadiLamport.mem_visibleProperty_iff]
  refine ⟨σ₃, ?_, Cslib.LTL.Word.stutterEquiv_refl _ _⟩
  exact (Cslib.AbadiLamport.mem_specificationProperty_iff _ _ _ _ _).mpr ⟨hσ₃beh, hσ₃L₁⟩

/-- The source visibly implements the target on this instance. -/
theorem lamp_implements :
    Cslib.AbadiLamport.visibleProperty states₁ F₁ N₁ L₁ ⊆
      Cslib.AbadiLamport.visibleProperty states₂ F₂ N₂ L₂ :=
  Cslib.AbadiLamport.refinementMapping_implements
    states₁ states₂ F₁ F₂ N₁ N₂ L₁ L₂ f hL₁ hL₂ hR1 hR2 hR3 hR4

/-- The same visible behavior is admitted by the target specification, by `lamp_implements`. -/
private theorem hσ₃vis₂ : (fun i => (σ₃ i).val.1) ∈
    Cslib.AbadiLamport.visibleProperty states₂ F₂ N₂ L₂ :=
  lamp_implements hσ₃vis

example : (fun _ => c₁) ∉ L₁ := by
  rintro ⟨i, hi⟩
  have hfalse : true = false := congrArg (fun s : ↥states₁ => s.val.1) hi
  cases hfalse

example : (fun _ => d₁) ∉ L₂ := by
  rintro ⟨j, hj⟩
  have hfalse : true = false := congrArg (fun s : ↥states₂ => s.val.1) hj
  cases hfalse

end CSLibExtTest.ComputerScience.RefinementMappings
