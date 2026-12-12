/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Matroid.HodgeRiemannInduction

/-!
# Hodge theory for matroids

The main theorem of K. Adiprasito, J. Huh and E. Katz, *Hodge theory for combinatorial
geometries*, Ann. of Math. 188 (2018), 381–452 (arXiv:1511.02888v2): the Chow ring `A*(M)_ℝ` of
a loopless matroid of rank `r + 1` (defined in `MathlibExt.Combinatorics.Matroid.ChowRing`)
carries a degree map `A^r(M)_ℝ ≅ ℝ` (Definition 5.9, Proposition 5.10) and satisfies the hard
Lefschetz theorem and the Hodge–Riemann relations with respect to the class `ℓ(c)` of any
strictly submodular function `c` (Theorem 1.4). The coefficients of the reduced characteristic
polynomial are the mixed degrees `μ_k(M) = deg(α_M^{r-k} β_M^k)` (Proposition 9.5); together
with the Hodge–Riemann relations in degree at most one this gives the log-concavity of
`μ_k(M)` (Proposition 9.8) and the Heron–Rota–Welsh conjecture (Theorem 9.9).

This file states and proves the hard Lefschetz theorem and the Hodge–Riemann relations. The degree
map is constructed in `MathlibExt.Combinatorics.Matroid.DegreeMap`, the mixed degrees are
identified in `MathlibExt.Combinatorics.Matroid.MixedDegrees`, and the Hodge–Riemann relations
for all tensor products of Chow rings of matroids, from which both theorems follow, are proved in
`MathlibExt.Combinatorics.Matroid.HodgeRiemannInduction`.

## Main results

* `hodgeRiemann`: the Hodge–Riemann relations (AHK Theorem 1.4 (2)).
* `hardLefschetz`: the hard Lefschetz theorem (AHK Theorem 1.4 (1)).
-/

@[expose] public section

namespace MathlibExt.Combinatorics.MatroidHodgeTheoryWanted

open MathlibExt.Combinatorics.Matroid.Chow MathlibExt.RingTheory.PoincareDuality

/-- **Hodge–Riemann relations for matroids** (Adiprasito, Huh and Katz, *Hodge theory for
combinatorial geometries*, Ann. of Math. 188 (2018), Theorem 1.4 (2)). Let `M` be a finite
loopless matroid of rank `r + 1`, `deg` its degree map and `ℓ = ℓ(c)` the class of a strictly
submodular function. For every `q ≤ r / 2`, the symmetric bilinear form
`(a₁, a₂) ↦ (-1)^q deg(a₁ ℓ^{r-2q} a₂)` on `A^q(M)_ℝ` is positive definite on the kernel of
multiplication by `ℓ^{r-2q+1}`: if `a ∈ A^q(M)_ℝ` is nonzero and `ℓ · ℓ^{r-2q} a = 0`, then
`(-1)^q deg(a ℓ^{r-2q} a) > 0`. -/
theorem hodgeRiemann {α : Type*} (M : _root_.Matroid α) [M.Finite] [M.Loopless]
    (r : ℕ) (hr : M.eRank = r + 1) (deg : ChowRing M →ₗ[ℝ] ℝ) (hdeg : IsDegreeMap M r deg)
    (c : Set α → ℝ) (hc : IsStrictlySubmodular M c) (q : ℕ) (hq : 2 * q ≤ r) (a : ChowRing M)
    (ha : a ∈ gradedPiece M q) (ha0 : a ≠ 0)
    (hker : ellClass M c * (ellClass M c ^ (r - 2 * q) * a) = 0) :
    0 < (-1) ^ q * deg (a * (ellClass M c ^ (r - 2 * q) * a)) := by
  rw [eq_chowDegree_of_isDegreeMap M hr hdeg]
  exact hodgeRiemann_ellClass_of_isAmple M hr (fun ℓ hℓ => ampleHodgeRiemann_chowList _ ℓ hℓ) hc
    q hq a ha ha0 hker

/-- **Hard Lefschetz theorem for matroids** (Adiprasito, Huh and Katz, *Hodge theory for
combinatorial geometries*, Ann. of Math. 188 (2018), Theorem 1.4 (1)). Let `M` be a finite
loopless matroid of rank `r + 1` and `ℓ = ℓ(c)` the class of a strictly submodular function. For
every `q ≤ r / 2`, multiplication by `ℓ^{r-2q}` is a bijection `A^q(M)_ℝ → A^{r-q}(M)_ℝ`: every
`b ∈ A^{r-q}(M)_ℝ` is `ℓ^{r-2q} a` for exactly one `a ∈ A^q(M)_ℝ`. -/
theorem hardLefschetz {α : Type*} (M : _root_.Matroid α) [M.Finite] [M.Loopless]
    (r : ℕ) (hr : M.eRank = r + 1) (c : Set α → ℝ) (hc : IsStrictlySubmodular M c) (q : ℕ)
    (hq : 2 * q ≤ r) (b : ChowRing M) (hb : b ∈ gradedPiece M (r - q)) :
    ∃! a : ChowRing M, a ∈ gradedPiece M q ∧ ellClass M c ^ (r - 2 * q) * a = b :=
  (isPoincareDualityAlgebra_chowRing M hr).hardLefschetz_of_hodgeRiemann
    (ellClass_mem_gradedPiece_one M c)
    (fun q hq a ha ha0 hker =>
      hodgeRiemann M r hr _ (chowDegree_isDegreeMap M hr) c hc q hq a ha ha0 hker)
    q hq b hb

end MathlibExt.Combinatorics.MatroidHodgeTheoryWanted
