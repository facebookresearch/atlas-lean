/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Domains.Chemistry.PotentialEnergySurfaces.PESModels

/-! # Teller's conical intersection normal form -/

@[expose] public section

open Domains.Chemistry.PotentialEnergySurfaces

namespace WantedExt.Chemistry.PotentialEnergySurfaces

open Filter Topology Asymptotics

/-- **Teller's conical intersection normal form.** As stated by Teller (1937, pp. 109–116), the
target statement to prove here: let $U\subseteq\mathbb R^m$ be open and let
$H:\mathbb R^m\to\mathbb R^{n\times n}$ be of class $C^1$ on $U$ with $H(R)$ symmetric for $R\in U$.
Let $R_0\in U$, let $e_0$ be a root of multiplicity exactly $2$ of the characteristic polynomial of
$H(R_0)$, let $u_0,u_1$ be orthonormal eigenvectors of $H(R_0)$ for $e_0$, and suppose the splitting
forms $\ell_1=\tfrac12(h_{00}-h_{11})$ and $\ell_2=h_{01}$, built from the linear coupling entries
$h_{ij}(q)=u_i\cdot\big(DH(R_0)[q]\,u_j\big)$, are linearly independent; let
$s=\tfrac12(h_{00}+h_{11})$. Then $m\ge2$, and for some $\delta>0$:

* near $R_0$, the set of $R\in U$ at which $H(R)$ has an eigenvalue $\mu$ with $|\mu-e_0|<\delta$ of
  multiplicity at least $2$ is the zero set of a $C^1$ submersion to $\mathbb R^2$ (a level-set
  chart at $R_0$);
* there are functions $E_+,E_-$ on $\mathbb R^m$ such that, for $q$ near $0$, the roots of the
  characteristic polynomial of $H(R_0+q)$ within $\delta$ of $e_0$, counted with multiplicity, are
  exactly $E_-(q)$ and $E_+(q)$;
* $E_\pm(q)=e_0+s(q)\pm\sqrt{\ell_1(q)^2+\ell_2(q)^2}+o(\|q\|)$ as $q\to0$.

Source: E. Teller, *The Crossing of Potential Surfaces*, The Journal of Physical Chemistry 41
(1937), pp. 109–116 (not read; unverified), <https://doi.org/10.1021/j150379a010>; J. Rawlinson,
*Eigenvalue crossings in equivariant families of matrices*, arXiv:2410.18068v1 (2024), §2, p. 3, for
the degeneracy set as the zero set of a map to $\mathbb R^2$ that is transverse to $0$, a
submanifold of codimension $2$, crediting J. von Neumann and E. P. Wigner, *Über das Verhalten von
Eigenwerten bei adiabatischen Prozessen*, Physikalische Zeitschrift 30 (1929). -/
public theorem_wanted conicalIntersection_local_form {m n : ℕ}
    (U : Set (EuclideanSpace ℝ (Fin m))) (hU : IsOpen U)
    (H : EuclideanSpace ℝ (Fin m) → Fin n → Fin n → ℝ) (hH : ContDiffOn ℝ 1 H U)
    (hsym : ∀ R ∈ U, ∀ i j, H R i j = H R j i)
    (R₀ : EuclideanSpace ℝ (Fin m)) (hR₀ : R₀ ∈ U) (e₀ : ℝ)
    (hmult : Polynomial.rootMultiplicity e₀ (Matrix.of (H R₀)).charpoly = 2)
    (u : Fin 2 → Fin n → ℝ) (hu : IsOrthonormalEigenpair (Matrix.of (H R₀)) e₀ u)
    (hind : ConicalFormsIndependent H R₀ u) :
    2 ≤ m ∧ ∃ δ : ℝ, 0 < δ ∧
      IsLevelSetChartAt 1 {R ∈ U | ∃ μ : ℝ, |μ - e₀| < δ ∧
        2 ≤ Polynomial.rootMultiplicity μ (Matrix.of (H R)).charpoly} 2 R₀ ∧
      ∃ Ep Em : EuclideanSpace ℝ (Fin m) → ℝ,
        (∀ᶠ q in 𝓝 0, (Matrix.of (H (R₀ + q))).charpoly.roots.filter
          (fun μ => |μ - e₀| < δ) = {Em q, Ep q}) ∧
        (fun q => Ep q - (e₀ + conicalShift H R₀ u q +
          Real.sqrt (conicalForm₁ H R₀ u q ^ 2 + conicalForm₂ H R₀ u q ^ 2)))
          =o[𝓝 0] (fun q => ‖q‖) ∧
        (fun q => Em q - (e₀ + conicalShift H R₀ u q -
          Real.sqrt (conicalForm₁ H R₀ u q ^ 2 + conicalForm₂ H R₀ u q ^ 2)))
          =o[𝓝 0] (fun q => ‖q‖)

end WantedExt.Chemistry.PotentialEnergySurfaces
