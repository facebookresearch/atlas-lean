/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.SystemsBiology.RankOneLyapunov.Network
public import Mathlib.Topology.Order.LeftRightNhds
public import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The right directional test for a finite maximum -/

open Filter Matrix Set
open scoped Topology

@[expose] public section

namespace Domains.Biology.SystemsBiology.RankOneLyapunov

/-- Nonpositivity of the upper right Dini derivative. Each strictly positive
upper bound must hold eventually for the right difference quotient; equality
at zero is allowed. No ambient gradient is assumed to exist.

Source: Al-Radhawi, Angeli and Sontag, [S1 Text §1.1.1, Eq. (2)](https://doi.org/10.1371/journal.pcbi.1007681.s001). -/
def DiniNonpositive {E : Type*} [Add E] [SMul ℝ E] (V : E → ℝ) (r v : E) : Prop :=
  ∀ ε > (0 : ℝ), ∀ᶠ t in 𝓝[>] (0 : ℝ), (V (r + t • v) - V r) / t ≤ ε

/-- A convex piecewise-linear candidate, represented as the maximum of finitely
many linear forms. Including the zero form ensures nonnegativity. Including both
signs of each row gives the infinity seminorm of the vector of row evaluations.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Eq. (5) and Methods, Piecewise linear RLFs](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/). -/
noncomputable def polyValue {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype K] [Nonempty K] (ℓ : K → E →L[ℝ] ℝ) (r : E) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun k => ℓ k r

/-- Active forms are all those attaining the maximum, including every tie.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Eq. (5) and S1 Text §2.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/). -/
noncomputable def activeForms {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype K] [Nonempty K] (ℓ : K → E →L[ℝ] ℝ) (r : E) : Finset K := by
  classical
  exact Finset.univ.filter fun k => ℓ k r = polyValue ℓ r

/-- At least one form attains the maximum of the nonempty finite family.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Eq. (5)](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/).

This is finite attainment, allowing more than one active form. -/
theorem activeForms_nonempty {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype K] [Nonempty K] (ℓ : K → E →L[ℝ] ℝ) (r : E) : (activeForms ℓ r).Nonempty := by
  classical
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' (s := Finset.univ) Finset.univ_nonempty
    (fun k => ℓ k r)
  exact ⟨k, by simpa [activeForms] using (show ℓ k r = polyValue ℓ r from hk.symm)⟩

/-- The right slope of the finite maximum is the largest slope of an active
form, not the slope of an arbitrarily chosen maximizer.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Eq. (5) and S1 Text §§1.1.1 and 2.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/).

This is the directional formula for a maximum of linear forms. -/
noncomputable def polySlope {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype K] [Nonempty K] (ℓ : K → E →L[ℝ] ℝ) (r v : E) : ℝ :=
  (activeForms ℓ r).sup' (activeForms_nonempty ℓ r) fun k => ℓ k v

/-- The right directional formula is exact on a sufficiently small positive step.
Every inactive form has a strict gap at the base point and cannot dominate there.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Eq. (5) and S1 Text §1.1.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/).

Use continuity to exclude the finitely many inactive forms, and nonnegative
step size to take the maximum of the active slopes. -/
theorem polyValue_eventually {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype K] [Nonempty K] (ℓ : K → E →L[ℝ] ℝ) (r v : E) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), polyValue ℓ (r + t • v) = polyValue ℓ r + t * polySlope ℓ r v := by
  classical
  have he (k : K) : ∀ᶠ t in 𝓝[>] (0 : ℝ), ℓ k (r + t • v) ≤
      polyValue ℓ r + t * polySlope ℓ r v := by
    have hb : ℓ k r ≤ polyValue ℓ r := Finset.le_sup' (fun k => ℓ k r) (Finset.mem_univ k)
    rcases hb.lt_or_eq with hlt | hEq
    · have hL : ContinuousAt (fun t : ℝ => ℓ k (r + t • v)) 0 := by fun_prop
      have hR : ContinuousAt (fun t : ℝ => polyValue ℓ r + t * polySlope ℓ r v) 0 := by fun_prop
      exact ((hL.eventually_lt hR (by simpa using hlt)).filter_mono nhdsWithin_le_nhds).mono
        fun _ h => h.le
    · have hm : k ∈ activeForms ℓ r := by simp [activeForms, hEq]
      have hs : ℓ k v ≤ polySlope ℓ r v := Finset.le_sup' (fun k => ℓ k v) hm
      filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
      simpa only [map_add, map_smul, smul_eq_mul, hEq] using
        add_le_add_right (mul_le_mul_of_nonneg_left hs ht.le) (polyValue ℓ r)
  obtain ⟨k, hk, hs⟩ := Finset.exists_mem_eq_sup' (activeForms_nonempty ℓ r) (fun k => ℓ k v)
  have hx : ℓ k r = polyValue ℓ r := by simpa [activeForms] using hk
  have hs' : polySlope ℓ r v = ℓ k v := hs
  filter_upwards [Filter.eventually_all.mpr he] with t ht
  apply le_antisymm
  · exact Finset.sup'_le _ _ fun i _ => ht i
  · rw [← hx, hs', ← smul_eq_mul, ← map_smul, ← map_add]
    exact Finset.le_sup' (fun k => ℓ k (r + t • v)) (Finset.mem_univ k)

/-- A finite maximum is weakly decreasing to the right precisely when every
active form has nonpositive directional slope. The right Dini test does not
require differentiability at a tied face.

Source: Al-Radhawi, Angeli and Sontag, [PMC7058358, Eq. (5), S1 Text §§1.1.1 and 2.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC7058358/).

The exact short-step increment yields the ordinary right slope and hence its Dini sign. -/
theorem poly_dini_iff {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype K] [Nonempty K] (ℓ : K → E →L[ℝ] ℝ) (r v : E) :
    DiniNonpositive (polyValue ℓ) r v ↔ ∀ k ∈ activeForms ℓ r, ℓ k v ≤ 0 := by
  have hq : ∀ᶠ t in 𝓝[>] (0 : ℝ), (polyValue ℓ (r + t • v) - polyValue ℓ r) / t =
      polySlope ℓ r v := by
    filter_upwards [polyValue_eventually ℓ r v, eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))]
      with t he ht
    rw [he, add_sub_cancel_left, mul_div_cancel_left₀ _ (show 0 < t from ht).ne']
  rw [← Finset.sup'_le_iff (activeForms_nonempty ℓ r)]
  change DiniNonpositive (polyValue ℓ) r v ↔ polySlope ℓ r v ≤ 0
  constructor
  · intro hd
    by_contra! hp
    obtain ⟨t, he, ht⟩ := (hq.and (hd (polySlope ℓ r v / 2) (by linarith))).exists
    rw [he] at ht
    linarith
  · intro h ε hε
    exact hq.mono fun _ ht => ht.trans_le (h.trans hε.le)

end Domains.Biology.SystemsBiology.RankOneLyapunov
