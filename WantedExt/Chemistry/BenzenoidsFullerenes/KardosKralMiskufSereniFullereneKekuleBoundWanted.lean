/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Domains.Chemistry.BenzenoidsFullerenes.BenzenoidFullereneModels

/-!
# Kardoš–Král'–Miškuf–Sereni exponential Kekulé count theorem for fullerenes

Every fullerene with `n` vertices has at least `2^((n - 380)/61)` perfect matchings (Kekulé
structures).

Source: F. Kardoš, D. Král', J. Miškuf and J.-S. Sereni, *Fullerene graphs have exponentially
many perfect matchings*, Journal of Mathematical Chemistry 46 (2009), 443–447,
https://doi.org/10.1007/s10910-008-9471-7.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace WantedExt.Chemistry.BenzenoidsFullerenes

open Domains.Chemistry.BenzenoidsFullerenes

/-- Kardoš–Král'–Miškuf–Sereni: every fullerene `F` with `n` vertices has `Φ(F) ≥ 1` Kekulé
structures (Petersen's theorem) and `Φ(F) ≥ 2^((n - 380)/61)`, a real power; the second bound
is informative only for `n > 380`.

Source: F. Kardoš, D. Král', J. Miškuf and J.-S. Sereni, Journal of Mathematical Chemistry 46
(2009), 443–447, https://doi.org/10.1007/s10910-008-9471-7. -/
public theorem_wanted fullerene_kekuleCount_exponential {V : Type*} (F : FullereneGraph V) :
    1 ≤ kekuleCount F.graph ∧
      (2 : ℝ) ^ (((Nat.card V : ℝ) - 380) / 61) ≤ (kekuleCount F.graph : ℝ)

end WantedExt.Chemistry.BenzenoidsFullerenes
