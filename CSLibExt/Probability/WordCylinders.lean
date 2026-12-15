/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Probability.WordSources
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable
import Mathlib.Data.List.OfFn

/-!
# Cylinder probabilities of a labeled Markov chain

Conditioning on the next emission sums over its hidden destination. Iterating this
identity shows that the observable cylinder has the sum of the products of the edge
probabilities of exactly the paths with the given labels (Michaliszyn–Otop, §2.1).
-/

@[expose] public section

namespace Cslib.Automata.WordProbability

open MeasureTheory ProbabilityTheory MathlibExt.Probability.MarkovChainConstruction
open scoped ENNReal

noncomputable section

variable {α S : Type*}

/-- A cylinder fixes exactly the coordinates occupied by a finite prefix. -/
def wordCylinder (w : List α) : Set (ℕ → α) := ⋂ i : Fin w.length, {p | p i = w.get i}

theorem measurableSet_wordCylinder [MeasurableSpace α] [MeasurableSingletonClass α]
    (w : List α) : MeasurableSet (wordCylinder w) :=
  MeasurableSet.iInter fun i => (measurable_pi_apply i.val) (measurableSet_singleton _)

namespace MarkovSource

variable [Fintype α] [Fintype S] (M : MarkovSource α S)
  [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace S] [MeasurableSingletonClass S]

private abbrev paths := markovChainMeasure M.emissionKernel (M.row M.initial).toMeasure

open Classical in
private theorem integrate_row (s : S) (a : α) (g : S → ℝ≥0∞) :
    (∫⁻ e : α × S, (if e.1 = a then g e.2 else 0) ∂(M.row s).toMeasure) =
      ∑ t, M.row s (a, t) * g t := by
  classical
  rw [lintegral_fintype, Fintype.sum_prod_type]
  simp [ite_mul, mul_comm]

/-- Integrate a function of the first `n + 1` emissions times a function of the next one. -/
private theorem integrate_next (n : ℕ) (H : ((i : Finset.Iic n) → α × S) → ℝ≥0∞)
    (g : α × S → ℝ≥0∞) :
    (∫⁻ p, H (Preorder.frestrictLe n p) * g (p (n + 1)) ∂paths M) =
      ∫⁻ p, H (Preorder.frestrictLe n p) *
        (∫⁻ e, g e ∂(M.row (p n).2).toMeasure) ∂paths M := by
  have hH := measurable_of_countable H
  have hg := measurable_of_countable g
  let f (z : ((i : Finset.Iic n) → α × S) × (α × S)) := H z.1 * g z.2
  have hf : Measurable f := (hH.comp measurable_fst).mul (hg.comp measurable_snd)
  have step := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ => α × S) (μ₀ := (M.row M.initial).toMeasure)
    (κ := markovLiftKernel M.emissionKernel) (a := n)
  change (∫⁻ p, f (Preorder.frestrictLe n p, p (n + 1)) ∂paths M) = _
  rw [← lintegral_map hf (by fun_prop : Measurable
    (fun p : ℕ → α × S => (Preorder.frestrictLe n p, p (n + 1))))]
  change (M.paths.map (Preorder.frestrictLe n)) ⊗ₘ markovLiftKernel M.emissionKernel n =
    M.paths.map (fun p => (Preorder.frestrictLe n p, p (n + 1))) at step
  rw [← step, Measure.lintegral_compProd hf]
  rw [lintegral_map _ (Preorder.measurable_frestrictLe n)]
  · apply lintegral_congr
    intro p
    change (∫⁻ e, H (Preorder.frestrictLe n p) * g e ∂(M.row (p n).2).toMeasure) = _
    exact lintegral_const_mul _ hg
  · exact hf.lintegral_kernel_prod_right

omit [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
  [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem pathMass_append (E : S → α → S → ℝ≥0∞) (g : S → ℝ≥0∞) (u v : List α)
    (s : S) : pathMass E g (u ++ v) s = pathMass E (pathMass E g v) u s := by
  induction u generalizing s with
  | nil => rfl
  | cons a u ih => simp [pathMass, ih]

open Classical in
private theorem integrate_prefix (n : ℕ) (f : Fin (n + 1) → α) (g : S → ℝ≥0∞) :
    (∫⁻ p, (if ∀ i : Fin (n + 1), (p i).1 = f i then g (p n).2 else 0) ∂M.paths) =
      pathMass (fun s a t => M.row s (a, t)) g (List.ofFn f) M.initial := by
  classical
  induction n generalizing g with
  | zero =>
    have h := markovChainMeasure_initial_distribution M.emissionKernel (M.row M.initial).toMeasure
    let G (e : α × S) := if e.1 = f 0 then g e.2 else 0
    change (M.paths.map (fun p => p 0)) = _ at h
    have hmap := lintegral_map (μ := M.paths) (measurable_of_countable G) (measurable_pi_apply 0)
    rw [h] at hmap
    simpa [Fin.forall_fin_one, List.ofFn_succ, pathMass, G] using
      hmap.symm.trans (M.integrate_row M.initial (f 0) g)
  | succ n ih =>
    let a := f (Fin.last (n + 1))
    let u (i : Fin (n + 1)) := f i.castSucc
    let H (p : (i : Finset.Iic n) → α × S) : ℝ≥0∞ :=
      if ∀ i : Fin (n + 1), (p ⟨i, Finset.mem_Iic.mpr (Nat.le_of_lt_succ i.isLt)⟩).1 = u i
        then 1 else 0
    let G (e : α × S) := if e.1 = a then g e.2 else 0
    let g' (s : S) := ∑ t, M.row s (a, t) * g t
    calc
      _ = ∫⁻ p, H (Preorder.frestrictLe n p) * G (p (n + 1)) ∂M.paths := by
        apply lintegral_congr
        intro p
        simp only [Fin.forall_iff_castSucc, Fin.val_last, Fin.val_castSucc, H, G, u, a,
          Preorder.frestrictLe]
        split_ifs <;> simp_all
      _ = _ := M.integrate_next n H G
      _ = ∫⁻ p, (if ∀ i : Fin (n + 1), (p i).1 = u i then g' (p n).2 else 0) ∂M.paths := by
        apply lintegral_congr
        intro p
        rw [show (∫⁻ e, G e ∂(M.row (p n).2).toMeasure) = g' (p n).2 from
          M.integrate_row (p n).2 a g]
        by_cases h : ∀ i : Fin (n + 1), (p i).1 = u i <;> simp [H, Preorder.frestrictLe, h]
      _ = _ := ih u g'
      _ = _ := by
        rw [List.ofFn_succ' f, List.concat_eq_append, pathMass_append]
        rfl

/-- The cylinder with prefix `w` has mass equal to the sum of labeled path products. -/
theorem wordLaw_cylinder (w : List α) : M.wordLaw (wordCylinder w) = M.prefixMass w := by
  classical
  rw [wordLaw, Measure.map_apply (by fun_prop) (measurableSet_wordCylinder w)]
  cases w with
  | nil => simp [wordCylinder, prefixMass, pathMass]
  | cons a w =>
    let u := a :: w
    let T := (fun (p : ℕ → α × S) i => (p i).1) ⁻¹' wordCylinder u
    have hT : MeasurableSet T := (measurableSet_wordCylinder u).preimage (by fun_prop)
    change M.paths T = M.prefixMass u
    rw [← setLIntegral_one, ← lintegral_indicator hT]
    have h := M.integrate_prefix w.length (fun i => u.get i) (fun _ => 1)
    simpa [T, Set.indicator_apply, wordCylinder, Set.mem_iInter, prefixMass, List.ofFn_get, u]
      using h

end MarkovSource

end

end Cslib.Automata.WordProbability
