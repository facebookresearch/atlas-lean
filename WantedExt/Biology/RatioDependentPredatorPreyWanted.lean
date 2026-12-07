/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Coexistence equilibrium of the ratio-dependent predator-prey model

Prey `P` and predator `Q` densities obeying the ratio-dependent (Michaelis-Menten in the
ratio `P / Q`) kinetics `Ṗ = P (a - b P) - c P Q / (m Q + P)` and
`Q̇ = -d Q + f P Q / (m Q + P)`, with prey growth rate `a > 0`, crowding coefficient `b > 0`,
capture rate `c > 0`, half-saturation constant `m > 0`, conversion rate `f > 0` and predator
death rate `d > 0`. Besides the predator-free equilibrium `(a / b, 0)`, the system has an
interior (coexistence) equilibrium if and only if `f > d` and `a m f - c f + c d > 0`, and it
is then unique, at `P* = ((a m - c) f + c d) / (b m f)` and
`Q* = (f - d) (a m f - c f + c d) / (b d m² f)`.

Recorded here: the predator-free equilibrium and the interior-equilibrium existence
iff with the explicit unique point. The source prints the predator-free point as `(1, 0)`,
which is an equilibrium of the displayed system only when `a = b`; setting `Q = 0` and
`Ṗ = 0` gives `P = a / b`, stated here.

Sources: S.-B. Hsu, T.-W. Hwang and Y. Kuang, "Global analysis of the Michaelis-Menten-type
ratio-dependent predator-prey system", J. Math. Biol. 42 (2001), 489-506,
doi:10.1007/s002850100079, §2.1, p. 493, and p. 503 (the existence condition, with carrying
capacity `K = a / b`); M. W. Yasin, N. Ahmed, M. S. Iqbal, A. Raza, M. Rafiq, E. M. T. Eldin and
I. Khan, "Spatio-temporal numerical modeling of stochastic predator-prey model",
Sci. Rep. 13 (2023), doi:10.1038/s41598-023-28324-6, Results and discussion section,
equilibria of Eqs. (2)-(3) (the explicit interior point).
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic

@[expose] public section

namespace WantedExt.Biology.RatioDependentPredatorPreyWanted

/-- **Prey rate.** The prey component `P (a - b P) - c P Q / (m Q + P)` of the
ratio-dependent vector field at `(P, Q)`. -/
noncomputable def preyRate (a b c m P Q : ℝ) : ℝ :=
  P * (a - b * P) - c * P * Q / (m * Q + P)

/-- **Predator rate.** The predator component `-d Q + f P Q / (m Q + P)` of the
ratio-dependent vector field at `(P, Q)`. -/
noncomputable def predatorRate (d f m P Q : ℝ) : ℝ :=
  -d * Q + f * P * Q / (m * Q + P)

/-- **Equilibrium.** `(P, Q)` is an equilibrium of the ratio-dependent model with parameters
`a, b, c, m, f, d`: both rates vanish there. With a quotient by `0` taken to be `0`, `(0, 0)` is
an equilibrium. -/
def IsEquilibrium (a b c m f d P Q : ℝ) : Prop :=
  preyRate a b c m P Q = 0 ∧ predatorRate d f m P Q = 0

/-- **Interior equilibrium.** `(P, Q)` is an interior (coexistence) equilibrium: both densities
are positive and `(P, Q)` is an equilibrium. -/
def IsInteriorEquilibrium (a b c m f d P Q : ℝ) : Prop :=
  0 < P ∧ 0 < Q ∧ IsEquilibrium a b c m f d P Q

/-- **Coexistence equilibrium of the ratio-dependent predator-prey model.** Let `a, b, c, m, f,
d > 0`. Then `(a / b, 0)` is an equilibrium; an interior equilibrium exists if and only if
`f > d` and `a m f - c f + c d > 0`; and every interior equilibrium is the explicit point
`P = ((a m - c) f + c d) / (b m f)`,
`Q = (f - d) (a m f - c f + c d) / (b d m ^ 2 f)`. The predator-free point is stated as
`(a / b, 0)` (the source prints `(1, 0)`, an equilibrium only when `a = b`).

Sources: Hsu, Hwang and Kuang (2001), doi:10.1007/s002850100079, §2.1, p. 493, and p. 503
(the existence condition, with carrying capacity `K = a / b`); Yasin et al. (2023),
doi:10.1038/s41598-023-28324-6, Results and discussion section, equilibria of Eqs. (2)-(3)
(the explicit interior point). -/
public theorem_wanted coexistence_iff (a b c m f d : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hc : 0 < c) (hm : 0 < m) (hf : 0 < f) (hd : 0 < d) :
    IsEquilibrium a b c m f d (a / b) 0 ∧
      ((∃ P Q, IsInteriorEquilibrium a b c m f d P Q) ↔
        (d < f ∧ 0 < a * m * f - c * f + c * d)) ∧
      ∀ P Q, IsInteriorEquilibrium a b c m f d P Q →
        P = ((a * m - c) * f + c * d) / (b * m * f) ∧
          Q = (f - d) * (a * m * f - c * f + c * d) / (b * d * m ^ 2 * f)

end WantedExt.Biology.RatioDependentPredatorPreyWanted
