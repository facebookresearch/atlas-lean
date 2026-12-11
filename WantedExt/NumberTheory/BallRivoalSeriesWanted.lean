/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.SpecialFunctions.GeneralizedHypergeometric

@[expose] public section

namespace MetaMathlibExt.BallRivoal

noncomputable def rationalFunction (a r n : ℕ) (t : ℂ) : ℂ :=
  2 * (n.factorial : ℂ) ^ (a - 2 * r) * (t + (n : ℂ) / 2) *
    (ascPochhammer ℂ (r * n)).eval (t - (r * n : ℕ)) *
    (ascPochhammer ℂ (r * n)).eval (t + (n : ℂ) + 1) /
    ((ascPochhammer ℂ (n + 1)).eval t) ^ a

/-- **Ball–Rivoal series.** For natural numbers `a`, `r`, and `n` with `a` even,
`a ≥ 4`, `1 ≤ r < a / 2`, and `n ≥ 1`, define the complex-valued function on
`{z : ℂ | |z| ≥ 1}` by
$$
S_n(z) = \sum_{k=1}^{\infty} R_n(k) z^{-k}, \qquad
R_n(t) = 2(n!)^{a-2r}(t+n/2)
  \frac{(t-rn)_{rn}(t+n+1)_{rn}}{(t)_{n+1}^{a}}.
$$
Here `(x)_m = x(x+1)⋯(x+m-1)` is `ascPochhammer`, with `(x)_0 = 1`.
The sum is the unconditional complex `tsum`, indexed by `k + 1` for `k : ℕ`;
it has value zero when the family is not summable. The helper `rationalFunction`
uses totalized complex division, giving value zero at a vanishing denominator.

Sources: K. Ball and T. Rivoal, *Irrationalité d'une infinité de valeurs de la
fonction zêta aux entiers impairs*, Invent. Math. 146 (2001), 193–207, §2,
[doi:10.1007/s002220100168](https://doi.org/10.1007/s002220100168);
T. Rivoal, *La fonction zêta de Riemann prend une infinité de valeurs irrationnelles
aux entiers impairs*, C. R. Acad. Sci. Paris, Série I, 331 (2000), 267–270,
[arXiv:math/0008051v1](https://arxiv.org/abs/math/0008051v1);
S. Fischler, *Irrationalité de valeurs de zêta (d'après Apéry, Rivoal, …)*,
Astérisque 294 (2004), 27–62, §2.2–§2.3,
[arXiv:math/0303066v1](https://arxiv.org/abs/math/0303066v1). -/
public def_wanted ballRivoalSeries (a r n : ℕ) (ha : Even a) (ha4 : 4 ≤ a)
    (hr1 : 1 ≤ r) (hr : r < a / 2) (hn : 1 ≤ n) :
    {S : {z : ℂ // 1 ≤ ‖z‖} → ℂ //
      ∀ z, S z = ∑' k : ℕ,
        rationalFunction a r n ((k + 1 : ℕ) : ℂ) * (z.val⁻¹) ^ (k + 1)}

end MetaMathlibExt.BallRivoal
