# Filtered Künneth formula over a field

Let $k$ be a field. A *finite filtered complex* is a bounded cochain complex $C$ of finite-dimensional vector spaces over $k$ with subcomplexes $F^pC$, $p\in\mathbb Z$, such that $F^{p+1}C\subseteq F^pC$ for all $p$, $F^pC=C$ for some $p$ and $F^pC=0$ for some $p$. Its cohomology carries the filtration

$$
F^pH^n(C)=\operatorname{im}\bigl(H^n(F^pC)\to H^n(C)\bigr).
$$

For two finite filtered complexes $C$ and $C'$ filter the tensor product complex $C\otimes_kC'$ by $F^p(C\otimes C')=\sum_{a+b=p}F^aC\otimes F^bC'$; it is again a finite filtered complex. Then the map

$$
\bigoplus_{i+j=n}H^i(C)\otimes_kH^j(C')\longrightarrow H^n(C\otimes_kC'),\qquad [x]\otimes[y]\longmapsto[x\otimes y],
$$

is an isomorphism for every $n$, and for every $p$ it maps $\sum_{i+j=n}\sum_{a+b=p}F^aH^i(C)\otimes F^bH^j(C')$ onto $F^pH^n(C\otimes_kC')$.

## Depends on

- [Cochain complexes](../complexes-and-homology/cochain-complex.md)
- [Tensor product of homological complexes](../complexes-and-homology/bicomplexes-total-complexes-and-tensor-products/tensor-product-chain-complexes.md)

## Proof depends on

- [Every vector space has a basis](../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/existence-of-bases/exists-basis.md), with the extension of a linearly independent family to a basis (`Module.Basis.extend` in Mathlib), for bases that are adapted to the filtration and for a linear form that vanishes on one filtration step

The proof splits a finite filtered complex into complexes of dimension one and two.

## Expansion

A good expansion has a page for the splitting: every finite filtered complex over a field is a direct sum, compatible with the filtrations, of one-dimensional complexes and of complexes with a basis $x,dx$. The formula then follows for the summands. The statement without the filtrations is the field case of the [algebraic Künneth formula](algebraic-kunneth-formula.md), which is stated there for free abelian groups.

## Sources

- C. A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, §3.6: background for the Künneth formula without filtrations (not read; unverified).

The statement for filtered complexes and its proof are derived here.
