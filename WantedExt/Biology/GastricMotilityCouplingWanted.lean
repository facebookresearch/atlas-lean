/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! # Electrical and second-messenger coupling in the gastric motility network -/

@[expose] public section

namespace WantedExt.Biology.GastricMotilityCouplingWanted

open scoped BigOperators NNReal

/-- The neighbours of `i` in a chain of `N` cells without wraparound: the indices `j : Fin N` with
`j.val + 1 = i.val` or `i.val + 1 = j.val`. Lean index `i` labels cell `i.val + 1` when the cells
are numbered from 1. -/
def chainNeighbours (N : ℕ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter fun j => j.val + 1 = i.val ∨ i.val + 1 = j.val

/-- The coupling map for two chains of `N ≥ 2` ICC and smooth-muscle cells each, paired at the
same index. The tuple order is ICC electrical current, calcium flux, IP₃ flux,
SM electrical current, and paired ICC–SM current. End cells have one neighbour and
interior cells have two. Voltages are real; concentrations and the fixed coefficients
are nonnegative. Concentrations are coerced to real numbers before subtraction.

This map takes supplied state coordinates; it does not specify an initial-value problem.

Source: M. A. Ahmed, S. Venugopal and R. Jung, "Engaging biological oscillators through
second messenger pathways permits emergence of a robust gastric slow-wave during
peristalsis", PLOS Computational Biology 17(12) (2021), e1009644, Methods, Eqs. (5)–(10)
and the paragraph following Eq. (10); Results, subsection "A biologically realistic gastric
motility network (GMN) model for the stomach", the paragraph beginning "The gastric motility
network architecture consists of", and Fig 2, https://doi.org/10.1371/journal.pcbi.1009644. -/
def_wanted electricalAndSecondMessengerCoupling (N : ℕ) (hN : 2 ≤ N)
    (G G_SM P_Ca P_IP3 g_coup : ℝ≥0)
    (V U : Fin N → ℝ) (c p : Fin N → ℝ≥0) :
    { coupling : Fin N → ℝ × ℝ × ℝ × ℝ × ℝ //
      (∀ i : Fin N, (chainNeighbours N i).card =
        if i.val = 0 ∨ i.val + 1 = N then 1 else 2) ∧
      ∀ i : Fin N, coupling i =
        ((G : ℝ) * ∑ j ∈ chainNeighbours N i, (V i - V j),
         -(P_Ca : ℝ) * ∑ j ∈ chainNeighbours N i, ((c i : ℝ) - (c j : ℝ)),
         -(P_IP3 : ℝ) * ∑ j ∈ chainNeighbours N i, ((p i : ℝ) - (p j : ℝ)),
         (G_SM : ℝ) * ∑ j ∈ chainNeighbours N i, (U i - U j),
         (g_coup : ℝ) * (V i - U i)) }

end WantedExt.Biology.GastricMotilityCouplingWanted
