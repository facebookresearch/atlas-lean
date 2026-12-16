/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Homology
import Mathlib.Algebra.Category.Grp.Biproducts

/-!
# Integral homology groups of spheres

We give the unreduced answer as a single isomorphism indexed by the sphere dimension and the
homological degree. At the intersection of the two exceptional degrees, $H_0(S^0)$ has rank two.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1,
  Corollary 2.14, p. 114, and the comparison of ordinary and reduced homology on p. 110.
  Page numbers here are those of that edition.
-/

public section

open CategoryTheory Limits ZeroObject

namespace AlgebraicTopology

/-- **Integral singular homology of spheres.** For $n,k\ge 0$, let $S^n$ be the unit sphere
in $\mathbb R^{n+1}$ with its subspace topology. If $n>0$, then $H_k(S^n;\mathbb Z)$ is
isomorphic to $\mathbb Z$ for $k=0$ and for $k=n$, and is trivial in every other degree.
For the two-point space $S^0$, the group in degree zero is $\mathbb Z\oplus\mathbb Z$ and
all positive-degree groups are trivial.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Corollary 2.14, p. 114 (reduced homology), and p. 110 (comparison with
ordinary homology). -/
noncomputable def singularHomologySphereIntegralIso (n k : ℕ) :
    singularHomologyℤ k (TopCat.sphere.{0} n) ≅
      (if n = 0 ∧ k = 0 then AddCommGrpCat.of (ℤ × ℤ)
       else if k = 0 ∨ k = n then AddCommGrpCat.of ℤ else 0) := by
  split_ifs with h h'
  · obtain ⟨rfl, rfl⟩ := h
    exact sphereZeroH0Iso (AddCommGrpCat.of ℤ) ≪≫ AddCommGrpCat.biprodIsoProd _ _
  · by_cases hk : k = 0
    · subst k
      exact spherePositiveH0Iso (AddCommGrpCat.of ℤ) n (fun hn => h ⟨hn, rfl⟩)
    · have hkn := h'.resolve_left hk
      subst n
      exact sphereHomologyDiagonalIso (AddCommGrpCat.of ℤ) k hk
  · exact (isZero_sphereHomology_of_ne (AddCommGrpCat.of ℤ) n k
      (fun hk => h' (Or.inl hk)) (fun hkn => h' (Or.inr hkn))).isoZero

end AlgebraicTopology
