/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Analysis.Integration.RiemannNullSuperlevels

open RiemannNullSuperlevels MeasureTheory BoxIntegral Set TopologicalSpace

variable {I : Box (Fin 1)}

private theorem positive_box {ι : Type*} [Fintype ι] (J : Box ι) : 0 < volume (Box.Icc J) := by
  rw [Box.Icc_def, Real.volume_Icc_pi, ← ENNReal.ofReal_prod_of_nonneg
    (fun i _ => sub_nonneg.mpr (J.lower_le_upper i)), ENNReal.ofReal_pos]
  exact Finset.prod_pos fun i _ => sub_pos.mpr (J.lower_lt_upper i)

-- Lebl II, Exercise 10.4.13: the exception is a null subset of the original rectangle.
example {ι : Type*} [Fintype ι] {J : Box ι} {f : (ι → ℝ) → ℝ}
    (hn : ∀ x ∈ Box.Icc J, 0 ≤ f x) (hz : HasIntegral J .Riemann f BoxAdditiveMap.volume 0) :
    ∃ E ⊆ Box.Icc J, volume E = 0 ∧ ∀ x ∈ Box.Icc J \ E, f x = 0 := by
  obtain ⟨-, hs, hE, hgood⟩ := exceptional_set hn hz
  exact ⟨_, hs, hE, fun x hx => ((hgood x hx.1).mp hx.2).1⟩

-- On a positive-volume box a strictly positive integrable function has strictly positive integral.
example {ι : Type*} [Fintype ι] {J : Box ι} {f : (ι → ℝ) → ℝ} {v : ℝ}
    (hf : HasIntegral J .Riemann f BoxAdditiveMap.volume v) (hp : ∀ x ∈ Box.Icc J, 0 < f x) :
    0 < v := by
  have hn (x) (hx : x ∈ Box.Icc J) := (hp x hx).le
  have hv : 0 ≤ v := hf.integral_eq ▸ BoxIntegral.integral_nonneg hn volume
  apply lt_of_le_of_ne hv; rintro rfl
  obtain ⟨-, -, hE, hgood⟩ := exceptional_set hn hf
  apply (positive_box J).ne'
  apply measure_mono_null _ hE; intro x hx; by_contra h
  exact (hp x hx).ne' (((hgood x hx).mp h).1)

-- A rectangle with a collapsed side is already null, so it can itself be the exceptional set.
example {n : ℕ} (a b : Fin n → ℝ) (i : Fin n) (hi : a i = b i) (f : (Fin n → ℝ) → ℝ) :
    ∃ E ⊆ Icc a b, volume E = 0 ∧ ∀ x ∈ Icc a b \ E, f x = 0 := by
  refine ⟨Icc a b, Subset.rfl, ?_, by simp⟩
  rw [Real.volume_Icc_pi]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

-- A unit spike has tagged integral zero, even at a boundary point allowed as a tag.
example (p : Fin 1 → ℝ) : HasIntegral I .Riemann (({p} : Set (Fin 1 → ℝ)).indicator
    (fun _ => (1 : ℝ))) BoxAdditiveMap.volume 0 := by
  classical
  let f := ({p} : Set (Fin 1 → ℝ)).indicator (fun _ => (1 : ℝ))
  have hb (x) : |f x| ≤ 1 := by by_cases h : x = p <;> simp [f, h]
  have hn (x) : 0 ≤ f x := by by_cases h : x = p <;> simp [f, h]
  apply (hasIntegral_zero_iff ⟨1, fun x _ => hb x⟩ (fun x _ => hn x)).mpr
  intro c hc
  apply measure_mono_null (t := {p}) (closure_minimal ?_ isClosed_singleton) (measure_singleton p)
  rintro x ⟨-, hx⟩; by_contra h
  have h0 : f x = 0 := indicator_of_notMem h _
  exact hc.not_ge (h0 ▸ hx)

-- A dense countable indicator has null positive levels, but does not have tagged integral zero.
example (J : Box (Fin 1)) : ∃ T ⊆ Box.Icc J, T.Countable ∧ volume T = 0 ∧
    ¬ HasIntegral J .Riemann (T.indicator fun _ => (1 : ℝ)) BoxAdditiveMap.volume 0 := by
  classical
  obtain ⟨T, ht, hS, hd⟩ := exists_countable_dense_subset (Box.Icc J)
  refine ⟨T, hS, ht, ht.measure_zero _, ?_⟩; intro hz
  let f := T.indicator fun _ => (1 : ℝ)
  have hb (x) : |f x| ≤ 1 := by by_cases hx : x ∈ T <;> simp [f, hx]
  have hn (x) : 0 ≤ f x := by by_cases hx : x ∈ T <;> simp [f, hx]
  have he := (hasIntegral_zero_iff ⟨1, fun x _ => hb x⟩ (fun x _ => hn x)).mp hz 1 zero_lt_one
  have sub : T ⊆ {x ∈ Box.Icc J | 1 ≤ f x} := fun x hx => ⟨hS hx, by simp [f, hx]⟩
  exact (positive_box J).ne' (measure_mono_null (hd.trans (closure_mono sub)) he)
