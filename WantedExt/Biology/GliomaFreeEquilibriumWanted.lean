/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.ODE.LinearizedStability

@[expose] public section

namespace WantedExt.Biology.GliomaFreeEquilibriumWanted

open Filter
open scoped Topology

/-- **Stability of the glioma-free equilibrium under combined chemotherapy and
anti-angiogenic therapy.** For strictly positive real model parameters, let
\(F(z)=1\) for \(z>0\) and \(F(z)=0\) otherwise, and let
\(d_i(g_4,y)=d_{i0}+d_{i1}g_4+d_{i2}y\) for \(i\in\{1,2,5\}\).
For the seven-dimensional model below, with real state coordinates ordered as
\((g_1,g_2,g_3,g_4,g_5,q,y)\), use the domain \(\Omega\) where
\(a_1+g_1,a_2+g_2,a_4+g_4,a_5+g_5,1+\tau g_4>0\).
Put \(q_0=\phi/\psi\),
\(y_0=\delta/\gamma\), and \(E_0=(0,0,0,0,0,q_0,y_0)\).
If \(p_1<d_1(0,y_0)q_0/a_1\),
\(p_2-u-\rho<d_2(0,y_0)q_0/a_2\), \(p_3<\rho\), and
\(p_4<d_4y_0/a_4\), then \(E_0\) is an equilibrium and is locally
asymptotically stable: some \(r>0\) admits a solution on \([0,\infty)\)
from every initial state within sup-norm distance \(r\) of \(E_0\);
for every \(\varepsilon>0\), some \(\eta>0\) ensures that every such
global solution initially within \(\eta\) stays within \(\varepsilon\);
and every global solution initially within \(r\) converges to \(E_0\).
Solutions remain in \(\Omega\), have the right derivative at zero, and have the
usual derivative at positive times. The fourth inequality is equivalent to
\(\delta>p_4\gamma a_4/d_4\).

Source: L. Hanum, N. Susyanto and D. Ertiningsih, "Mathematical Model of the Impact
of Chemotherapy and Anti-Angiogenic Therapy on Drug Resistance in Glioma Growth"
(2023), Sections 2 and 3, Teorema 3.1 and 3.2,
https://doi.org/10.48550/arXiv.2308.11212. -/
theorem_wanted glioma_free_equilibrium_locally_asymptotically_stable
    (p1 p2 p3 p4 beta1 beta2 beta3 a1 a2 a4 a5
      d10 d11 d12 d20 d21 d22 d50 d51 d52 d4
      c1 c2 c4 c5 tau u rho mu alpha phi psi delta gamma : ℝ)
    (hp : 0 < p1 ∧ 0 < p2 ∧ 0 < p3 ∧ 0 < p4)
    (hbeta : 0 < beta1 ∧ 0 < beta2 ∧ 0 < beta3)
    (ha : 0 < a1 ∧ 0 < a2 ∧ 0 < a4 ∧ 0 < a5)
    (hd1 : 0 < d10 ∧ 0 < d11 ∧ 0 < d12)
    (hd2 : 0 < d20 ∧ 0 < d21 ∧ 0 < d22)
    (hd5 : 0 < d50 ∧ 0 < d51 ∧ 0 < d52)
    (hd4 : 0 < d4)
    (hc : 0 < c1 ∧ 0 < c2 ∧ 0 < c4 ∧ 0 < c5)
    (hrates : 0 < tau ∧ 0 < u ∧ 0 < rho ∧ 0 < mu ∧ 0 < alpha)
    (hagents : 0 < phi ∧ 0 < psi ∧ 0 < delta ∧ 0 < gamma)
    (h1 : p1 < (d10 + d12 * (delta / gamma)) * (phi / psi) / a1)
    (h2 : p2 - u - rho < (d20 + d22 * (delta / gamma)) * (phi / psi) / a2)
    (h3 : p3 < rho)
    (h4 : p4 < d4 * (delta / gamma) / a4) :
    let F : ℝ → ℝ := fun z => if 0 < z then 1 else 0
    let d1 : ℝ → ℝ → ℝ := fun e y => d10 + d11 * e + d12 * y
    let d2 : ℝ → ℝ → ℝ := fun e y => d20 + d21 * e + d22 * y
    let d5 : ℝ → ℝ → ℝ := fun e y => d50 + d51 * e + d52 * y
    let q0 := phi / psi
    let y0 := delta / gamma
    let E0 : Fin 7 → ℝ := ![0, 0, 0, 0, 0, q0, y0]
    let Omega : Set (Fin 7 → ℝ) := {x | 0 < a1 + x 0 ∧ 0 < a2 + x 1 ∧
      0 < a4 + x 3 ∧ 0 < a5 + x 4 ∧ 0 < 1 + tau * x 3}
    let f : (Fin 7 → ℝ) → Fin 7 → ℝ := fun x =>
      let g1 := x 0
      let g2 := x 1
      let g3 := x 2
      let g4 := x 3
      let g5 := x 4
      let q := x 5
      let y := x 6
      let v1 := p1 * g1 * (1 - g1) - beta1 * g1 * (g2 + g3) -
        d1 g4 y * (g1 * q) / (a1 + g1)
      ![v1,
        p2 * g2 * (1 - (g2 + g3) / (1 + tau * g4)) - beta2 * g1 * g2 -
          u * F q * g2 - rho * F y * g2 - d2 g4 y * (g2 * q) / (a2 + g2),
        p3 * g3 * (1 - (g2 + g3) / (1 + tau * g4)) - beta3 * g1 * g3 +
          u * F q * g2 - rho * F y * g3,
        mu * (g2 + g3) + p4 * g4 * (1 - g4) - d4 * (g4 * y) / (a4 + g4),
        alpha * v1 * F (-v1) * g5 - d5 g4 y * (g5 * q) / (a5 + g5),
        phi - (psi + c1 * g1 / (a1 + g1) + c2 * g2 / (a2 + g2) +
          c5 * g5 / (a5 + g5)) * q,
        delta - (gamma + c4 * g4 / (a4 + g4)) * y]
    f E0 = 0 ∧
      (p4 < d4 * y0 / a4 ↔ delta > p4 * gamma * a4 / d4) ∧
      ∃ r : ℝ, 0 < r ∧
        (∀ z : Fin 7 → ℝ, ‖z - E0‖ < r →
          ∃ x : ℝ → Fin 7 → ℝ, x 0 = z ∧
            ∀ t : ℝ, 0 ≤ t → x t ∈ Omega ∧
              HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) ∧
        (∀ epsilon : ℝ, 0 < epsilon → ∃ eta : ℝ, 0 < eta ∧
          ∀ x : ℝ → Fin 7 → ℝ,
            (∀ t : ℝ, 0 ≤ t → x t ∈ Omega ∧
              HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
            ‖x 0 - E0‖ < eta → ∀ t : ℝ, 0 ≤ t → ‖x t - E0‖ < epsilon) ∧
        (∀ x : ℝ → Fin 7 → ℝ,
          (∀ t : ℝ, 0 ≤ t → x t ∈ Omega ∧
            HasDerivWithinAt x (f (x t)) (Set.Ici 0) t) →
          ‖x 0 - E0‖ < r → Tendsto x atTop (𝓝 E0))

end WantedExt.Biology.GliomaFreeEquilibriumWanted
