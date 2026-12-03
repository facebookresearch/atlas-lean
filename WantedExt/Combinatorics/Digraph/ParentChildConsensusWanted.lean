/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Digraph.ParentChildConsensus

/-!
# Unanimous arcs in parent-child consensus trees

Single-tree and clusterwise existence statements in Aguse, Qi and El-Kebir,
*Summarizing the solution space in tumor phylogeny inference by multiple consensus trees*,
§3.1, Lemma 2 and Corollary 2, <https://doi.org/10.1093/bioinformatics/btz312>.
-/

@[expose] public section

namespace ParentChildConsensus

open Finset

/-- Every arc common to the observations of this fiber belongs to its representative. -/
def RetainsCommon {V I : Type*} (T : I → Tree V) (A : Finset I) (R : Tree V) : Prop :=
  ∀ e, (∀ i ∈ A, e ∈ (T i).1) → e ∈ R.1

/-- Some unrestricted single-tree optimum retains the unanimous arcs (Lemma 2).
No observed-union condition is imposed on its remaining arcs. -/
public theorem_wanted exists_unanimous_single {V I : Type*} [DecidableEq V] [Finite V]
    (T : I → Tree V) (A : Finset I) (hne : A.Nonempty) (hd : Set.InjOn T A) :
    ∃ R, (∀ Q, cost T A R ≤ cost T A Q) ∧ RetainsCommon T A R

/-- Some optimum has the edges shared by the observations in each nonempty cluster
(Corollary 2); the quantifier concerns the assigned fiber only. -/
public theorem_wanted exists_unanimous_multiple {V : Type*} [DecidableEq V] [Finite V]
    {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (T : Fin n → Tree V) (hd : Function.Injective T) :
    ∃ (σ : Clustering (Fin n) (Fin k)) (R : Fin k → Tree V), Optimal T σ R ∧
      ∀ s, RetainsCommon T (univ.filter (σ.1 · = s)) (R s)

end ParentChildConsensus
