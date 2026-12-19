/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib
public import WantedExt.Analysis.TenMartiniWanted

@[expose] public section

namespace WantedExt.Analysis.FreeBandRigidityWanted

open MathlibExt.Analysis.TenMartiniWanted.Analysis.TenMartini

def IsSchrodingerOperator (b : ℤ → ℝ) (W : EllTwo →L[ℂ] EllTwo) : Prop :=
  ∀ (u : EllTwo) (n : ℤ),
    W u n = u (n - 1) + ((b n : ℂ) * u n) + u (n + 1)

/-- **Free-band rigidity for a whole-line discrete Schrödinger operator.** Let $(b_n)_{n\in\mathbb
Z}$ be a bounded sequence of real numbers, and let $W$ be the operator on $\ell^2(\mathbb Z)$
defined by $(Wu)_n=u_{n-1}+b_nu_n+u_{n+1}$. Let $W_0$ be the free operator, the case $b_n=0$ for
every $n$. If the entire spectrum of $W$ lies in $[-2,2]$, that is, $\sigma(W)\subset[-2,2]$, then
$W=W_0$: $b_n=0$ for every $n$.

Source: R. Killip and B. Simon, Sum rules for Jacobi matrices and their applications to spectral theory, Ann. of Math. 158 (2003), 253-321, §10, Theorem 10.1, p. 313; proof p. 317, https://arxiv.org/abs/math-ph/0112008v2. See also F. Paulin, Complements de theorie spectrale et d'analyse harmonique, Exercise E.53(4). -/
public theorem_wanted free_band_rigidity (b : ℤ → ℝ) (W : EllTwo →L[ℂ] EllTwo)
    (hb : Bornology.IsBounded (Set.range b))
    (hW : IsSchrodingerOperator b W)
    (hspec : spectrum ℂ W ⊆ Complex.ofReal '' (Set.Icc (-2 : ℝ) 2)) :
    ∀ n : ℤ, b n = 0

end WantedExt.Analysis.FreeBandRigidityWanted
