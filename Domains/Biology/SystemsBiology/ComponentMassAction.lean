/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.SystemsBiology.LinearEliminationSteadyState
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Tactic.Ring

/-! # From mass-action reactions to the connected-component equations

In a non-interacting component each complex contains at most one component species, with
coefficient one. For an open component, represent an absent species by its auxiliary vertex at
activity one. Reactions with neither endpoint in the eliminated species contribute only to the
core equations. Thus every remaining reaction has a source and destination vertex of a single
component and two core complexes. This is a presentation by reactions, not by an assumed
Laplacian identity. Repeated edges and loops are allowed.
-/

@[expose] public section

namespace SystemsBiology.LinearElimination

open MvPolynomial Finset Matrix
open MathlibExt.Biology.Dynamics.ComplexBalanced
open WantedExt.Biology.LaplacianDynamicsMatrixTreeWanted (rateMatrix)

/-- One mass-action reaction `a + s → b + t` in component coordinates: a unit component
reactant and product (possibly the auxiliary vertex), core exponent vectors, and rate constant.

Sources: Feliu and Wiuf (2012), §§4, 8, Lemma 8.3, https://doi.org/10.1137/110847305. -/
structure Transfer (C V : Type*) where
  /-- The unit component reactant, or the auxiliary vertex for an inflow.

Sources: Feliu and Wiuf (2012), §8, Lemma 8.3. -/
  src : V
  /-- The unit component product, or the auxiliary vertex for an outflow.

Sources: Feliu and Wiuf (2012), §8, Lemma 8.3. -/
  dst : V
  /-- Core stoichiometric coefficients of the reactant complex.

Sources: Feliu and Wiuf (2012), §4, equation (4.2). -/
  reactant : C →₀ ℕ
  /-- Core stoichiometric coefficients of the product complex.

Sources: Feliu and Wiuf (2012), §4, equation (4.2). -/
  product : C →₀ ℕ
  /-- Nonnegative rate constant; a zero-rate reaction contributes no labelled edge.

Sources: Feliu and Wiuf (2012), §4; allowing inactive reactions is a generalization. -/
  rate : NNReal

namespace Transfer

variable {C V R : Type*} [DecidableEq V]

/-- A family of transfers is the reaction network on core and component vertices with reactant
and product exponents as specified, and unit exponent at each transfer's component endpoint.

Sources: Feliu and Wiuf (2012), §§3–4, §8, Lemma 8.3. -/
def network (T : R → Transfer C V) : ReactionNetwork (C ⊕ V) R where
  src r := Sum.elim (T r).reactant (fun i => if i = (T r).src then 1 else 0)
  prod r := Sum.elim (T r).product (fun i => if i = (T r).dst then 1 else 0)

/-- Collect the finitely many transfers by ordered endpoint pair, adding their rate-weighted
core monomials. Supply a root and either a nonnegative cut total or the open normalization.

Sources: Feliu and Wiuf (2012), §8, Lemma 8.3 and equations (8.2)–(8.4). -/
noncomputable def component [Fintype R] (T : R → Transfer C V) (r₀ : V) (total : Option NNReal) :
    Component C V where
  weight i j := ∑ r, if (T r).src = i ∧ (T r).dst = j then
    monomial (T r).reactant ((T r).rate : ℝ) else 0
  coeff_nonneg i j m := by
    classical
    rw [coeff_sum]
    apply sum_nonneg
    intro r _
    split_ifs
    · rw [coeff_monomial]; split_ifs <;> positivity
    · simp
  root := r₀
  cutTotal := total

private theorem flow (W : V → V → ℝ) [Fintype V] (u : V → ℝ) (j : V) :
    (u ᵥ* rateMatrix W) j = (∑ i, u i * W i j) - u j * ∑ i, W j i := by
  classical
  change (∑ i, u i * rateMatrix W i j) = _
  rw [← add_sum_erase _ _ (mem_univ j), ← add_sum_erase _ (fun i => u i * W i j) (mem_univ j),
    ← add_sum_erase _ (W j) (mem_univ j)]
  have he : ∑ i ∈ univ.erase j, u i * rateMatrix W i j = ∑ i ∈ univ.erase j, u i * W i j := by
    apply sum_congr rfl
    intro i hi
    simp [rateMatrix, ne_of_mem_erase hi]
  rw [he]
  simp only [rateMatrix, ↓reduceIte]
  ring

/-- For finite core, vertex and reaction types, the component coordinates of the actual
mass-action vector field of the transfers are the row action of their collected generator.
The identity holds at arbitrary real assignments, even on the boundary and for self-loops.

Sources: Feliu and Wiuf (2012), §8, Lemma 8.3 and equations (8.2)–(8.4). -/
theorem massAction_eq_generator [Fintype C] [Fintype V] [Fintype R] (T : R → Transfer C V)
    (r₀ : V) (total : Option NNReal) (y : C → ℝ) (u : V → ℝ) (j : V) :
    (network T).massActionField (fun r => (T r).rate) (Sum.elim y u) (.inr j) =
      (u ᵥ* (component T r₀ total).generator y) j := by
  classical
  let q := fun r => (↑(T r).rate : ℝ) * ∏ c, y c ^ (T r).reactant c
  let W := fun i j => eval y ((component T r₀ total).weight i j)
  have hW (i j : V) : W i j = ∑ r, if (T r).src = i ∧ (T r).dst = j then q r else 0 := by
    simp only [W, component, eval_sum]
    apply sum_congr rfl
    intro r _
    split_ifs <;> simp [eval_monomial, q, Finsupp.prod_fintype]
  have hin : (∑ i, u i * W i j) = ∑ r, if (T r).dst = j then u (T r).src * q r else 0 := by
    simp_rw [hW, Finset.mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    by_cases h : (T r).dst = j <;> simp [h, mul_ite]
  have hout : (∑ i, W j i) = ∑ r, if (T r).src = j then q r else 0 := by
    simp_rw [hW]
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    by_cases h : (T r).src = j <;> simp [h]
  change _ = (u ᵥ* rateMatrix W) j
  rw [flow, hin, hout, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply sum_congr rfl
  intro r _
  have hprod : (∏ i : V, u i ^ (if i = (T r).src then 1 else 0 : ℕ)) = u (T r).src := by
    simp [apply_ite (fun n : ℕ => _ ^ n)]
  simp only [network, Sum.elim_inr, Fintype.prod_sum_type, Sum.elim_inl, hprod]
  by_cases hs : (T r).src = j <;> by_cases hd : (T r).dst = j <;>
    simp [hs, hd, eq_comm, q] <;> ring

end Transfer

end SystemsBiology.LinearElimination
