/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.StochasticApproximation.AbsorbingTD.Trajectory

/-!
# Marked prefix mass one-step conservation

This module establishes a one-step conservation inequality for the mass of
finite transient paths selected by a persistent marking.
-/

@[expose] public section

open MeasureTheory Filter Topology Finset
open scoped ENNReal
open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.Algorithms.Lean.MarkovDecision

namespace Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates

variable (S T : Type*) [Fintype S] [Fintype T]

/-- Real weight of a finite transient string under a starting weight `ν`
and transient kernel `Q`: initial weight times the product of `Q` edges. -/
def prefixMassAt (C : ChainData S T) (nu : S → ℝ) (k : ℕ)
    (s : Fin (k + 1) → S) : ℝ :=
  nu (s 0) * ∏ ℓ : Fin k, C.Q (s ℓ.castSucc) (s ℓ.succ)

/-- Total real weight of the length-`(k+1)` strings satisfying `mark`. -/
noncomputable def markedMass (C : ChainData S T) (nu : S → ℝ) (k : ℕ)
    (mark : (Fin (k + 1) → S) → Prop) : ℝ := by
  classical
  exact ∑ s, if mark s then prefixMassAt S T C nu k s else 0

open Classical in
/-- One-step conservation: marked mass at `k` is at most the marked mass at
`k + 1` plus the exit mass from marked prefixes at `k`, for any marking
persistent under one transient extension. -/
theorem marked_prefix_mass_le_continue_add_exit
    (C : ChainData S T) (h : IsAbsorbingModel S T C)
    (nu : S → ℝ) (hnu : ∀ s, 0 ≤ nu s)
    (mark : ∀ k, (Fin (k + 1) → S) → Prop)
    (k : ℕ)
    (hpersist : ∀ (s : Fin (k + 1) → S), mark k s → ∀ (a : S),
      mark (k + 1) (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s))) :
    markedMass S T C nu k (mark k) ≤
      markedMass S T C nu (k + 1) (mark (k + 1)) +
        ∑ s : Fin (k + 1) → S, ∑ j : T,
          (if mark k s then prefixMassAt S T C nu k s else 0) *
            C.U (s (Fin.last k)) j := by
  classical
  have hWnn : ∀ (l : ℕ) (s : Fin (l + 1) → S),
      0 ≤ prefixMassAt S T C nu l s := by
    intro l s
    simp only [prefixMassAt]
    exact mul_nonneg (hnu _)
      (Finset.prod_nonneg fun ℓ _ => h.Q_nonneg _ _)
  have hold_prefix : ∀ (s : Fin (k + 1) → S) (a : S) (i : Fin (k + 1)),
      Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s) i.castSucc = s i :=
    fun s a i =>
      Fin.snoc_castSucc (α := fun _ : Fin (k + 1 + 1) => S) a s i
  have hold_last : ∀ (s : Fin (k + 1) → S) (a : S),
      Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s)
        (Fin.last (k + 1)) = a :=
    fun s a => Fin.snoc_last (α := fun _ : Fin (k + 1 + 1) => S) a s
  have hsplit : ∀ (s : Fin (k + 1) → S) (a : S),
      prefixMassAt S T C nu (k + 1)
          (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s))
        = prefixMassAt S T C nu k s * C.Q (s (Fin.last k)) a := by
    intro s a
    simp only [prefixMassAt]
    have h0 : (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s)) 0
        = s 0 := by
      have h00 : (0 : Fin (k + 1 + 1))
          = Fin.castSucc (0 : Fin (k + 1)) := by
        ext; simp
      rw [h00, hold_prefix s a 0]
    rw [h0]
    have hprod := Fin.prod_univ_castSucc
      (fun ℓ : Fin (k + 1) => C.Q
        ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s)) ℓ.castSucc)
        ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s)) ℓ.succ))
    have hold_eq : (∏ i : Fin k, C.Q
          ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s))
            i.castSucc.castSucc)
          ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s))
            i.castSucc.succ))
        = (∏ ℓ : Fin k, C.Q (s ℓ.castSucc) (s ℓ.succ)) := by
      apply Finset.prod_congr rfl
      intro ℓ _
      have hsucc : ℓ.castSucc.succ = ℓ.succ.castSucc :=
        Fin.succ_castSucc ℓ
      rw [hsucc, hold_prefix s a ℓ.castSucc, hold_prefix s a ℓ.succ]
    have hlast_eq : C.Q
          ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s))
            (Fin.last k).castSucc)
          ((Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s))
            (Fin.last k).succ)
        = C.Q (s (Fin.last k)) a := by
      have hmid : (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s))
            (Fin.last k).castSucc = s (Fin.last k) :=
        hold_prefix s a (Fin.last k)
      have hfin : (Fin.last k).succ = Fin.last (k + 1) :=
        Fin.succ_last k
      rw [hmid, hfin, hold_last s a]
    rw [hprod, hold_eq, hlast_eq, mul_assoc]
  have hreindex :
      (∑ t : Fin (k + 1 + 1) → S, if mark (k + 1) t
        then prefixMassAt S T C nu (k + 1) t else 0)
      = (∑ s : Fin (k + 1) → S, ∑ a : S,
        if mark (k + 1)
          (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s))
        then prefixMassAt S T C nu k s * C.Q (s (Fin.last k)) a else 0) := by
    have hE := Fintype.sum_equiv
      (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S))
      (fun p : S × (Fin (k + 1) → S) =>
        if mark (k + 1)
          (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) p)
        then prefixMassAt S T C nu k p.2 *
          C.Q (p.2 (Fin.last k)) p.1 else 0)
      (fun t => if mark (k + 1) t
        then prefixMassAt S T C nu (k + 1) t else 0)
      (by
        intro p
        obtain ⟨a, s⟩ := p
        simp only
        rw [hsplit s a])
    rw [← hE, Fintype.sum_prod_type, Finset.sum_comm]
  have hrow : ∀ s : Fin (k + 1) → S,
      (if mark k s then prefixMassAt S T C nu k s else 0)
        = (∑ a : S, if mark k s
            then prefixMassAt S T C nu k s * C.Q (s (Fin.last k)) a else 0)
          + (∑ j : T, if mark k s
            then prefixMassAt S T C nu k s * C.U (s (Fin.last k)) j else 0) := by
    intro s
    by_cases hms : mark k s
    · simp only [hms, ite_true]
      have h1 := h.row_sum (s (Fin.last k))
      rw [← Finset.mul_sum, ← Finset.mul_sum, ← mul_add, h1, mul_one]
    · simp [hms]
  have hpoint : ∀ (s : Fin (k + 1) → S) (a : S),
      (if mark k s
        then prefixMassAt S T C nu k s * C.Q (s (Fin.last k)) a else 0)
        ≤ (if mark (k + 1)
          (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s))
        then prefixMassAt S T C nu k s * C.Q (s (Fin.last k)) a else 0) := by
    intro s a
    by_cases hms : mark k s
    · have hmk := hpersist s hms a
      simp only [hms, hmk, reduceIte, le_refl]
    · simp only [hms, reduceIte]
      split
      · exact mul_nonneg (hWnn k s) (h.Q_nonneg _ _)
      · exact le_rfl
  have hcont : (∑ s : Fin (k + 1) → S, ∑ a : S, if mark k s
          then prefixMassAt S T C nu k s * C.Q (s (Fin.last k)) a else 0)
      ≤ (∑ s : Fin (k + 1) → S, ∑ a : S, if mark (k + 1)
          (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s))
        then prefixMassAt S T C nu k s * C.Q (s (Fin.last k)) a else 0) :=
    Finset.sum_le_sum fun s _ =>
      Finset.sum_le_sum fun a _ => hpoint s a
  have hexit : (∑ s : Fin (k + 1) → S, ∑ j : T, if mark k s
          then prefixMassAt S T C nu k s * C.U (s (Fin.last k)) j else 0)
      = (∑ s : Fin (k + 1) → S, ∑ j : T,
        (if mark k s then prefixMassAt S T C nu k s else 0) *
          C.U (s (Fin.last k)) j) := by
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro j _
    by_cases hms : mark k s <;> simp [hms]
  have hLHS : markedMass S T C nu k (mark k)
      = (∑ s : Fin (k + 1) → S, ∑ a : S, if mark k s
          then prefixMassAt S T C nu k s * C.Q (s (Fin.last k)) a else 0)
        + (∑ s : Fin (k + 1) → S, ∑ j : T, if mark k s
          then prefixMassAt S T C nu k s * C.U (s (Fin.last k)) j else 0) := by
    change (∑ s : Fin (k + 1) → S, if mark k s
      then prefixMassAt S T C nu k s else 0) = _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun s _ => hrow s
  have hmarked_succ : markedMass S T C nu (k + 1) (mark (k + 1))
      = (∑ s : Fin (k + 1) → S, ∑ a : S, if mark (k + 1)
          (Fin.snocEquiv (fun _ : Fin (k + 1 + 1) => S) (a, s))
        then prefixMassAt S T C nu k s * C.Q (s (Fin.last k)) a else 0) := by
    change (∑ t : Fin (k + 1 + 1) → S, if mark (k + 1) t
      then prefixMassAt S T C nu (k + 1) t else 0) = _
    exact hreindex
  rw [hLHS, hexit, hmarked_succ]
  exact add_le_add hcont (le_refl _)

end Cslib.MachineLearning.StochasticApproximation.AbsorbingTD.PathEstimates
