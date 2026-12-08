/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Omics.PanGenomeCurves
public import Mathlib.Data.Finset.Union

@[expose] public section

namespace WantedExt.Biology.ObservedPrevalencePoolingWanted

open Domains.Biology.Omics.PanGenomeCurves

/-- Pool indexed rows `a` and `b` by retaining their union at `a`, removing index `b`,
and retaining every other row. -/
def pooledRows {N : ℕ} {F : Type*} [DecidableEq F] (S : Fin N → Finset F)
    (a b : Fin N) (i : {i : Fin N // i ≠ b}) : Finset F :=
  if i.val = a then S a ∪ S b else S i.val

/-- The fraction of indexed rows recording a label, using the incidence frequency
of the pan-genome model. -/
noncomputable def observedPrevalence {I F : Type*} [Fintype I] [DecidableEq F]
    (S : I → Finset F) (f : F) : ℝ :=
  (sizeCurves.frequency (fun i f => f ∈ S i) f : ℝ) / Fintype.card I

/-- **Observed prevalence after pooling two site-visits.** Let `S` be `N ≥ 2` indexed
rows of finite recorded-label sets from an arbitrary common catalog, and let `a ≠ b`.
Replace these two rows by their union, retaining all other rows. There are `N - 1`
resulting rows. For every label `f`, its incidence frequency loses exactly one when
both pooled rows record it, and its resulting observed prevalence is
`(d_f - 𝟙{f ∈ S_a ∩ S_b}) / (N - 1)`, where `d_f` is its original incidence frequency.
The union of all recorded labels is unchanged. Observed prevalence need not be
preserved, as witnessed by two rows over `Bool`. Pooling changes the observational
unit; it does not correct for missing detections.

Sources: Colwell et al. (2012), “Sample-based incidence data” and the incidence
reference sample,
https://www.uvm.edu/~ngotelli/manuscriptpdfs/Colwell_et_al_2012_JPE.pdf;
Oscar Levin, *Discrete Mathematics: An Open Introduction*, “Additive and
Multiplicative Principles”, “Principle of Inclusion/Exclusion”,
https://discrete.openmathbooks.org/dmoi2/sec_counting-addmult.html. Colwell et al. supply
the incidence frequency and Levin the two-set identity; the sources do not prove the
pooling identity, the unchanged union or the example over `Bool`. -/
public theorem_wanted observedPrevalence_pooling {N : ℕ} {F : Type*} [DecidableEq F]
    (S : Fin N → Finset F) (a b : Fin N) (hN : 2 ≤ N) (hab : a ≠ b) :
    Fintype.card {i : Fin N // i ≠ b} = N - 1 ∧
    (∀ f : F,
      sizeCurves.frequency (fun i f => f ∈ pooledRows S a b i) f =
        sizeCurves.frequency (fun i f => f ∈ S i) f -
          (if f ∈ S a ∩ S b then 1 else 0) ∧
      observedPrevalence (pooledRows S a b) f =
        ((sizeCurves.frequency (fun i f => f ∈ S i) f -
          (if f ∈ S a ∩ S b then 1 else 0) : ℕ) : ℝ) / ((N - 1 : ℕ) : ℝ)) ∧
    Finset.univ.biUnion (pooledRows S a b) = Finset.univ.biUnion S ∧
    (∃ T : Fin 2 → Finset Bool,
      observedPrevalence (pooledRows T 0 1) true ≠ observedPrevalence T true)

end WantedExt.Biology.ObservedPrevalencePoolingWanted
