/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Set.Subsingleton
public import Mathlib.Order.Interval.Set.Defs
public import MathlibExt.Dynamics.Periodic.LiYorke
public import WantedExt.Dynamics.SharkovskyOrderWanted

/-! # Sharkovsky forcing theorem -/

@[expose] public section

namespace WantedExt.Dynamics.SharkovskyForcingWanted

/-- **Sharkovsky forcing theorem.** Let `I ⊆ ℝ` be a nondegenerate interval and let
`f : I → I` be continuous. If `f` has a point of minimal positive period `m`, then for every
positive integer `n` with `m ≻_S n`, `f` has a point of minimal period `n`.
Here `I.OrdConnected` expresses the interval condition, `I.Nontrivial` means that `I` contains
two distinct points, and `sharkovskyGT m n` means that `m` precedes `n` in the Sharkovsky order.

Sources: A. N. Sharkovskiĭ, "Coexistence of cycles of a continuous map of the line into itself",
Ukrainskiĭ Mat. Zh. 16 (1964), no. 1, 61–71; English translation in International Journal of
Bifurcation and Chaos 5 (1995), 1263–1273, https://doi.org/10.1142/S0218127495000934;
K. Burns and B. Hasselblatt, "The Sharkovsky Theorem: A Natural Direct Proof", American
Mathematical Monthly 118 (2011), no. 3, 229–244, Theorem 1.1,
https://doi.org/10.4169/amer.math.monthly.118.03.229;
L. Alsedà, J. Llibre, and M. Misiurewicz, Combinatorial Dynamics and Entropy in Dimension One,
2nd ed., World Scientific, 2000, Chapter 1, Theorem 1.1.1, https://doi.org/10.1142/4205. -/
theorem_wanted sharkovsky_forcing
    (I : Set ℝ) (hI : I.OrdConnected) (hI_nontrivial : I.Nontrivial)
    (f : I → I) (hf : Continuous f)
    (m : ℕ+) (hm : ∃ x : I, Function.minimalPeriod f x = (m : ℕ)) :
    ∀ (n : ℕ+), WantedExt.Dynamics.SharkovskyOrder.sharkovskyGT m n →
      ∃ y : I, Function.minimalPeriod f y = (n : ℕ)

end WantedExt.Dynamics.SharkovskyForcingWanted
