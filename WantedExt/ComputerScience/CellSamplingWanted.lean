/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.Lean.DataStructures.CellProbe
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic

@[expose] public section

set_option autoImplicit false

namespace Cslib.Algorithms.Lean.CellProbe

universe u

def Program.probedAddresses {cells width : Nat} {α : Type u}
    (program : Program cells width α) (memory : Memory cells width) : Finset (Fin cells) :=
  match program with
  | .pure _ => ∅
  | .read address next =>
    insert address ((next (memory address)).probedAddresses memory)
  | .write address value next =>
    insert address (next.probedAddresses (Function.update memory address value))
termination_by structural program

noncomputable def cellSampleProbability {S w : Nat} {A : Type u} (program : Program S w A)
    (memory : Memory S w) (Δ : Nat) : ℝ :=
  let samples := (Finset.univ : Finset (Fin S)).powersetCard Δ
  ((samples.filter fun C => program.probedAddresses memory ⊆ C).card : ℝ) /
    (samples.card : ℝ)

noncomputable def capturedQueries {S w : Nat} {Q A : Type u} [Fintype Q]
    (programs : Q → Program S w A) (memory : Memory S w)
    (C : Finset (Fin S)) : Finset Q := by
  classical
  exact Finset.univ.filter fun q => (programs q).probedAddresses memory ⊆ C

/-- **A fixed-size cell sample captures many queries of a static data structure.**
Let $f(d,q)$ be the required answer to query $q$ on input $d$. The structure has $S$ cells of
$w$ bits, with $S\le 2^w$, and answers every query in a finite set $Q$ using at most $t$ read or
write probes, counting repeats. Fix an input $d$ and suppose $2t\le\Delta\le S$.

Choose $C$ uniformly among the sets of exactly $\Delta$ addresses. A query is captured if all
addresses probed on the preprocessed memory for $d$ lie in $C$. Each fixed query is captured with
probability at least $((\Delta-t)/S)^t$, which is at least $(\Delta/(2S))^t$. Some such $C$
captures at least $|Q|(\Delta/(2S))^t$ queries. Each captured query $q$ returns $f(d,q)$ on every
initial memory agreeing with the preprocessed memory on $C$.

`Program.probedAddresses` follows adaptive reads and updates memory after writes. It counts each
address once; `Program.run` counts every probe. `cellSampleProbability` is the fraction of the
samples containing all the probed addresses, and `capturedQueries` is the set of captured queries.
The bounds use real arithmetic, with division by zero equal to zero and zeroth powers equal to one.
Empty memory ($S=\Delta=t=0$), zero probes, zero-width words and an empty query set are allowed.

Source: R. Panigrahy, K. Talwar and U. Wieder, "Lower Bounds on Near Neighbor Search via Metric
Expansion", FOCS 2010, arXiv:1005.0418v1, §2.1, proof of Theorem 2.1 (cell-sampling method).

Source: K. G. Larsen, "Higher Cell Probe Lower Bounds for Evaluating Polynomials", FOCS 2012
(background on cell-probe lower bounds). -/
theorem_wanted cellSampling {D Q A : Type u} [Fintype Q] (f : D × Q → A)
    (S w t Δ : Nat) (dataStructure : staticCellProbeStructure D Q A f S w t) (d : D)
    (hΔ_lower : 2 * t ≤ Δ) (hΔ_upper : Δ ≤ S) :
    (∀ q : Q, (((Δ : ℝ) - (t : ℝ)) / (S : ℝ)) ^ t ≤
      cellSampleProbability (dataStructure.val.2 q) (dataStructure.val.1 d) Δ) ∧
    ((Δ : ℝ) / (2 * (S : ℝ))) ^ t ≤ (((Δ : ℝ) - (t : ℝ)) / (S : ℝ)) ^ t ∧
    ∃ C : Finset (Fin S), C.card = Δ ∧
      (Fintype.card Q : ℝ) * ((Δ : ℝ) / (2 * (S : ℝ))) ^ t ≤
        ((capturedQueries dataStructure.val.2 (dataStructure.val.1 d) C).card : ℝ) ∧
      ∀ q ∈ capturedQueries dataStructure.val.2 (dataStructure.val.1 d) C,
        ∀ memory : Memory S w, (∀ address ∈ C, memory address = dataStructure.val.1 d address) →
          ((dataStructure.val.2 q).run memory).result = f (d, q)

end Cslib.Algorithms.Lean.CellProbe
