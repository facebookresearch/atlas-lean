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

namespace MathlibExt.Economics.IntertemporalChoice

/-- **Quasi-stationary discounted utility.** On a connected separable consumption space, take a
preference on streams containing all ultimately constant streams, with all prefixes used by the
axioms also in the domain. If the preference satisfies Axioms 1–7, it is represented by
`u (x 0) + lim_N ∑_{n < N} δ ^ (n + 1) * v (x (n + 1))`,
where the discounted tail denotes the limit of its partial sums in `ℝ` (not necessarily an
absolutely convergent series), `u` and `v` are nonconstant and continuous, and `0 < δ < 1`.
This states sufficiency only.

Derived here: conversely, such a representation satisfies Axioms 1–7 when every stream in the
domain has a constant equivalent and some `c, c'` have `u(c) > u(c')` and `v(c) > v(c')`.
The two conditions are not automatic: the test exhibits failure of constant equivalence;
opposite rankings by the two utilities prevent sensitivity even with constant equivalents.

Source: [Montiel Olea and Strzalecki,
*Axiomatization and measurement of quasi-hyperbolic discounting*
(§II.A–B, Theorem 1, advance-access pp. 6–8; Appendix I, proof of sufficiency,
pp. 27–31)][montielolea2014quasihyperbolic]. -/
theorem_wanted exists_represents_of_axioms {C : Type*} [TopologicalSpace C] [ConnectedSpace C]
    [TopologicalSpace.SeparableSpace C] (D : StreamDomain C) (R : D.streams → D.streams → Prop)
    (h : SatisfiesAxioms D R) : ∃ u v δ, Represents D R u v δ

end MathlibExt.Economics.IntertemporalChoice
