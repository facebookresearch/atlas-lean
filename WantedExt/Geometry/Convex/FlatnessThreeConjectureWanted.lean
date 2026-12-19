/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Three-dimensional flatness constant conjecture

Records the conjecture $\mathrm{Flt}(3) = 2 + \sqrt{2}$ (optimization constant `73a`): every
hollow (lattice-free) full-dimensional convex body in $\mathbb{R}^3$ has lattice width at most
$2 + \sqrt{2}$.
-/

@[expose] public section

namespace MathlibExt.Geometry.Convex.FlatnessThreeConjectureWanted

open scoped BigOperators

/-- **Hollow (lattice-free) convex body in $\mathbb{R}^3$.** A convex body $K \subseteq
\mathbb{R}^3$
is hollow with respect to $\mathbb{Z}^3$ if its topological interior contains no integer lattice
point (`∀ z : Fin 3 → ℤ, WithLp.toLp 2 (fun i => (z i : ℝ)) ∉ interior K`). -/
def IsHollow (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ z : Fin 3 → ℤ,
    WithLp.toLp 2 (fun i : Fin 3 => (z i : ℝ)) ∉ interior (K : Set (EuclideanSpace ℝ (Fin 3)))

/-- **Lattice width of a convex body in $\mathbb{R}^3$.** The lattice width $w(K)$ of a convex
body $K \subseteq \mathbb{R}^3$ is the infimum over all nonzero integer functionals
$u \in \mathbb{Z}^3 \setminus \{0\}$ of the directional width
$\max_{x \in K} (u \cdot x) - \min_{x \in K} (u \cdot x)$. Because $K$ is nonempty and
compact, each directional image is compact and nonempty, and the set of nonnegative widths over
$u \ne 0$ is nonempty and bounded below by $0$. -/
noncomputable def latticeWidth (K : ConvexBody (EuclideanSpace ℝ (Fin 3))) : ℝ :=
  sInf {w : ℝ | ∃ u : Fin 3 → ℤ, u ≠ 0 ∧
    w = sSup ((fun x : EuclideanSpace ℝ (Fin 3) => ∑ i : Fin 3, (u i : ℝ) * x i) ''
              (K : Set (EuclideanSpace ℝ (Fin 3)))) -
        sInf ((fun x : EuclideanSpace ℝ (Fin 3) => ∑ i : Fin 3, (u i : ℝ) * x i) ''
              (K : Set (EuclideanSpace ℝ (Fin 3))))}

/-- **Three-dimensional flatness constant conjecture.** Every full-dimensional hollow convex body
$K \subseteq \mathbb{R}^3$ (with nonempty interior containing no point of $\mathbb{Z}^3$)
has lattice width $w(K) \le 2 + \sqrt{2}$.

Combined with the explicit hollow tetrahedron of lattice width $2 + \sqrt{2}$ (Codenotti and
Santos, 2019; Averkov, Codenotti, Macchia and Santos, 2021), this universal upper bound is
equivalent to $C_{73} = \mathrm{Flt}(3) = 2 + \sqrt{2}$. As of 13 December 2026,
*Optimization Constants in Mathematics* (constant 73a, commit
`e43a740f04d2439fee8818e1def909ad3f679ae9`)
records the published upper bound $< 3.972$ and an unrefereed December 2026 preprint bound
$107/40 + 2/\sqrt{3} < 3.82971$ (Iqbal), while $\mathrm{Flt}(3) = 2 + \sqrt{2}$ remains
open; this `theorem_wanted` target neither proves nor assumes it.

Source: G. Codenotti and F. Santos, *Hollow polytopes of large width*, Proc. Amer. Math. Soc.
**148**(2) (2019), 835–850, https://doi.org/10.1090/proc/14721; G. Averkov, G. Codenotti,
A. Macchia and F. Santos, *A local maximizer for lattice width of 3-dimensional hollow bodies*,
Discrete Appl. Math. **298** (2021), 129–142, https://doi.org/10.1016/j.dam.2021.04.009;
D. Davis, P. Ivanisvili, T. Tao and contributors, *Optimization Constants in Mathematics* (2026),
constant 73a at commit `e43a740f04d2439fee8818e1def909ad3f679ae9`,
https://github.com/teorth/optimizationproblems/blob/e43a740f04d2439fee8818e1def909ad3f679ae9/constants/73a.md. -/
public theorem_wanted flatnessThreeConjecture (K : ConvexBody (EuclideanSpace ℝ (Fin 3)))
    (hint : (interior (K : Set (EuclideanSpace ℝ (Fin 3)))).Nonempty)
    (hhollow : IsHollow K) :
    latticeWidth K ≤ 2 + Real.sqrt 2

end MathlibExt.Geometry.Convex.FlatnessThreeConjectureWanted
