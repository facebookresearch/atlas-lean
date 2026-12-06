/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Security.Noninterference.PosetSoundness

/-!
# Volpano–Smith–Irvine noninterference

Termination-insensitive noninterference over an arbitrary partial order of security classes,
using the fixed-location IMP typing and semantics of `PosetSoundness`.
-/

public section

namespace Cslib.Security.InformationFlow

/-- **Volpano–Smith–Irvine type soundness.** Let `SC` be any partially ordered type of security
classes, finite or infinite, and let `Γ : D → SC` type every location in the common memory
domain `D`. Memories are represented by total IMP states restricted to `D`; security typing
forbids reads and writes outside `D`. The fixed-location IMP fragment uses natural-number
values, Boolean guards, assignment, sequencing, conditionals and while loops.

`PosetCmdSecure Γ ρ c` assigns command type `ρ cmd`: writes have class at least `ρ`, expression
types bound the classes of their reads, guards have class below the command type of their
branches or body, and command subtyping is contravariant. For every observer class `τ`, if
two executions of the same well-typed command terminate and their initial memories agree at
all locations of class at most `τ`, their final memories agree at those locations. This is
termination-insensitive noninterference. Taking `SC = Bool` and `τ = false` gives the usual
two-point order with low class `false` and high class `true`.

Sources: D. Volpano, C. Irvine and G. Smith, *A Sound Type System for Secure Flow Analysis*,
Journal of Computer Security 4(2–3):167–187, 1996, §3.1, Figures 2–3, Lemmas 4.1–4.2 and
Theorem 6.8, https://doi.org/10.3233/JCS-1996-42-304; A. Sabelfeld and A. C. Myers,
*Language-based information-flow security*, IEEE Journal on Selected Areas in Communications
21(1):5–19, 2003, §III, https://www.cs.cornell.edu/andru/papers/jsac/sm-jsac03.pdf.
This statement uses the fixed-location IMP fragment of the source's language. -/
theorem_wanted volpanoSmithIrvine_noninterference {SC : Type*} [PartialOrder SC]
    {D : Set ℕ} (Γ : D → SC) (ρ τ : SC) (c : IMP.Cmd) (μ μ' ν ν' : IMP.State)
    (hc : PosetCmdSecure Γ ρ c) (hμ : IMP.BigStep c μ μ') (hν : IMP.BigStep c ν ν')
    (hμν : LowEquiv Γ τ (μ ∘ Subtype.val) (ν ∘ Subtype.val)) :
    LowEquiv Γ τ (μ' ∘ Subtype.val) (ν' ∘ Subtype.val)

end Cslib.Security.InformationFlow
