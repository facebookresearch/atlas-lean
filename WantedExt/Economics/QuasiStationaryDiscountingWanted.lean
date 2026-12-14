/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.IntertemporalChoice.QuasiStationaryDiscounting

@[expose] public section

namespace QuasiStationaryDiscounting

/-- **Quasi-stationary discounted utility.** On a connected separable consumption space, take a
preference on streams containing all ultimately constant streams, with all prefixes used by the
axioms also in the domain. If the preference satisfies Axioms 1–7, it is represented by
`u (x 0) + ∑' n : ℕ, δ ^ (n + 1) * v (x (n + 1))` with nonconstant continuous `u` and `v`,
`0 < δ < 1`, and a summable real tail on every admissible stream. This states sufficiency only;
the printed converse cannot deduce constant equivalence from the discounted representation alone.

Source: [Montiel Olea and Strzalecki,
*Axiomatization and measurement of quasi-hyperbolic discounting*
(§II.A–B, Theorem 1, advance-access pp. 6–8; Appendix I, proof of sufficiency,
pp. 27–31)][montielolea2014quasihyperbolic]. -/
theorem_wanted exists_represents_of_axioms {C : Type*} [TopologicalSpace C] [ConnectedSpace C]
    [TopologicalSpace.SeparableSpace C] (D : StreamDomain C) (R : D.streams → D.streams → Prop)
    (h : SatisfiesAxioms D R) : ∃ u v δ, Represents D R u v δ

end QuasiStationaryDiscounting
