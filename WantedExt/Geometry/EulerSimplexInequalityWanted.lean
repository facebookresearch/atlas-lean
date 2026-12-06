/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Euler's inequality for simplices

For a non-degenerate `n`-simplex in `ℝⁿ`, the circumradius `R` is at least `n` times the
inradius `r`, with equality for the regular simplex. For `n = 2` this is Euler's inequality
`R ≥ 2r` for triangles; for `n = 3` it is `R ≥ 3r` for tetrahedra.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Affine.Simplex
public import Mathlib.Geometry.Euclidean.Circumcenter
public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

@[expose] public section

namespace MathlibExt.Geometry.EulerSimplexInequalityWanted

/-!
Source: Y.-D. Wu and Z.-H. Zhang, _On the circumradius of a special class of n-simplices_,
arXiv:1007.1602v2 (2010), inequality (1.1): "For the circumradius `R` and the inradius `r`, we
have the celebrated Euler's inequality `R ≥ nr`", for a non-degenerate `n`-simplex in Euclidean
`n`-space, https://arxiv.org/abs/1007.1602v2. S. Yang and S. Cheng, _Inequalities for inscribed
simplex and applications_, J. Inequal. Pure Appl. Math. 7(5) (2006), Art. 165, inequality (1.3)
and Corollary 1.2, with equality for the regular simplex; they credit the inequality to
M. S. Klamkin, _Inequality for a simplex_, SIAM Rev. 27(4) (1985), 576.

An `Affine.Simplex` in `EuclideanSpace ℝ (Fin n)` has affinely independent vertices by
construction (`s.independent`), so no separate non-degeneracy hypothesis is needed.
`s.circumradius` is the radius of the sphere through the vertices and `s.inradius` the radius
of the largest ball contained in the simplex; `s.Equilateral` means all edges share one length,
i.e. the simplex is regular.
-/

/-- **Euler's inequality for simplices.** For `n ≥ 1` and an `n`-simplex in `ℝⁿ`, the
circumradius is at least `n` times the inradius, with equality when the simplex is regular
(all edges of equal length). Sources: Wu–Zhang, arXiv:1007.1602v2, (1.1); Yang–Cheng, JIPAM
7(5), Art. 165, (1.3) and Corollary 1.2. -/
def eulerSimplexInequality : Prop :=
  ∀ (n : ℕ) [NeZero n] (s : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n),
    (n : ℝ) * s.inradius ≤ s.circumradius ∧
      (s.Equilateral → s.circumradius = (n : ℝ) * s.inradius)

/--
Euler's inequality for simplices holds: the circumradius of a non-degenerate `n`-simplex in
`ℝⁿ` (`n ≥ 1`) is at least `n` times its inradius, with equality for the regular simplex.
Sources: Y.-D. Wu and Z.-H. Zhang, _On the circumradius of a special class of n-simplices_,
arXiv:1007.1602v2 (2010), inequality (1.1), https://arxiv.org/abs/1007.1602v2; S. Yang and
S. Cheng, _Inequalities for inscribed simplex and applications_, J. Inequal. Pure Appl. Math.
7(5) (2006), Art. 165, inequality (1.3) and Corollary 1.2.
-/
public theorem_wanted eulerSimplexInequality_holds : eulerSimplexInequality

end MathlibExt.Geometry.EulerSimplexInequalityWanted
