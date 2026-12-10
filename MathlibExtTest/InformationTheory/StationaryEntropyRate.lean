/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.StationaryEntropyRate
import MathlibExt.Probability.ProbabilityMassFunction.Expectation

open InformationTheory Filter
open scoped Topology ENNReal

-- Sample a single symbol and repeat it for all time. These block laws are stationary
-- for an arbitrary countably valued law, even if its entropy is infinite.
private noncomputable def copies (q : PMF ℕ) (n : ℕ) : PMF (Fin n → ℕ) :=
  q.map fun x _ ↦ x

example (q : PMF ℕ) : IsStationaryBlockLaw (copies q) := by
  constructor <;> intro n <;> simp only [copies, PMF.map_comp] <;> rfl

-- A nonempty block has exactly the information in that one symbol.
private theorem copies_entropy (q : PMF ℕ) (n : ℕ) :
    entropyBits (copies q (n + 1)) = entropyBits q := by
  let f (x : ℕ) (_ : Fin (n + 1)) := x
  have hmass (x : ℕ) : q.map f (f x) = q x := by
    rw [PMF.map_apply]
    have he (y : ℕ) : f x = f y ↔ x = y := ⟨fun h ↦ congrFun h 0, congrArg f⟩
    simp only [he, tsum_ite_eq']
  change (q.map f).expectENN (fun y ↦ surprisal (q.map f y)) = _
  rw [PMF.expectENN_map]
  simp only [Function.comp_apply, hmass, PMF.expectENN, entropyBits]

-- If the repeated symbol has infinite entropy, normalized block entropy remains infinite.
example (q : PMF ℕ) (hq : entropyBits q = ∞) : HasEntropyRate (copies q) ∞ := by
  simp only [HasEntropyRate, copies_entropy, hq, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)]
  exact tendsto_const_nhds

-- But after observing even one copy, the next symbol is known exactly.
example (q : PMF ℕ) (n : ℕ) : blockPredictionEntropy (copies q) (n + 1) = 0 := by
  classical
  let f (x : ℕ) : (Fin (n + 1) → ℕ) × ℕ := (fun _ ↦ x, x)
  let g (x : ℕ) (_ : Fin (n + 1)) := x
  have hf : Function.Injective f := fun _ _ h ↦ congrArg Prod.snd h
  have hg : Function.Injective g := fun _ _ h ↦ congrFun h 0
  have hfst : (q.map f).map Prod.fst = q.map g := by rw [PMF.map_comp]; rfl
  have hpf (x : ℕ) : q.map f (f x) = q x := by simp [PMF.map_apply, hf.eq_iff]
  have hpg (x : ℕ) : q.map g (g x) = q x := by simp [PMF.map_apply, hg.eq_iff]
  have hq : ((copies q (n + 2)).map (fun x ↦ (Fin.init x, x (Fin.last (n + 1))))) = q.map f := by
    simp only [copies, PMF.map_comp]; rfl
  unfold blockPredictionEntropy
  rw [hq]
  change (q.map f).expectENN (fun t ↦ surprisal ((q.map f) t / (((q.map f).map Prod.fst) t.1))) = 0
  rw [PMF.expectENN_map, hfst]
  unfold PMF.expectENN
  apply tsum_eq_zero_iff.mpr
  intro x
  change q x * surprisal ((q.map f) (f x) / (q.map g) (g x)) = 0
  rw [hpf, hpg]
  by_cases h : q x = 0
  · simp [h]
  · simp [ENNReal.div_self h (q.apply_ne_top _), surprisal]
