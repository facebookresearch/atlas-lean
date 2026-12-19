/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.SemidirectProduct

namespace WantedExt.GroupTheory.SemidirectProductActingFactorNormalWanted

/-- **Normality of the acting factor in a semidirect product.** Let $H$ and $K$ be groups and
let $\varphi : K \to \operatorname{Aut}(H)$ be a homomorphism. Give $H \rtimes_\varphi K$ the
multiplication $(h,k)(h',k') = (h\,\varphi(k)(h'),kk')$. The subgroup
$1 \times K = \{(1,k) : k \in K\}$ is normal if and only if $\varphi(k)$ is the identity
automorphism of $H$ for every $k \in K$. Under this condition, the coordinate map
$e : H \rtimes_\varphi K \to H \times K$, $e(h,k) = (h,k)$, satisfies
$e(xy) = e(x)e(y)$ for all $x,y \in H \rtimes_\varphi K$, where $H \times K$ has the
direct-product multiplication.

Sources: K. Conrad, *Semidirect products*, Definition 3.1, p. 3, and Theorem 3.11, p. 7;
F. M. Goodman, [*Algebra: Abstract and Concrete*](https://homepage.divms.uiowa.edu/~goodman/algebrabook.dir/book.2.6.pdf),
ed. 2.6, §3.2, Proposition 3.2.3 and Remark 3.2.4, pp. 160–161;
J. S. Milne, [*Group Theory*](https://www.jmilne.org/math/CourseNotes/GT.pdf), v4.01, 3.12, p. 48;
R. Gardner, [*Supplement: Direct Products and Semidirect Products*](https://faculty.etsu.edu/gardnerr/5410/notes/SemiDirectProduct.pdf),
revision 2/5/2018, Theorem DF.5.10(2), pp. 6–7, and Proposition DF.5.11(1–3), p. 7. -/
public theorem_wanted inr_normal_iff_trivial
    (H K : Type*) [Group H] [Group K] (φ : K →* MulAut H) :
    ((SemidirectProduct.inr : K →* SemidirectProduct H K φ).range.Normal ↔
      ∀ k : K, φ k = 1) ∧
    ((∀ k : K, φ k = 1) →
      ∀ x y : SemidirectProduct H K φ,
        SemidirectProduct.equivProd (x * y) =
          SemidirectProduct.equivProd x * SemidirectProduct.equivProd y)

end WantedExt.GroupTheory.SemidirectProductActingFactorNormalWanted
