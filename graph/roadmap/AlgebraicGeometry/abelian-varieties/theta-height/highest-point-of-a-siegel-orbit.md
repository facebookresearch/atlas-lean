# A highest point of a Siegel orbit

Let $g\ge 1$ and let $\tau=X+iY$ be a symmetric complex $g\times g$ matrix with $Y$ positive definite, where $X,Y$ are real. For every real $a>0$ the set of values

$$
\{\det\operatorname{Im}(\gamma\cdot\tau):\gamma\in\operatorname{Sp}_{2g}(\mathbb Z),\quad
\det\operatorname{Im}(\gamma\cdot\tau)\ge a\}
$$

is finite. In particular there is $\gamma_0\in\operatorname{Sp}_{2g}(\mathbb Z)$ such that $\Omega=\gamma_0\cdot\tau$ satisfies

$$
\det\operatorname{Im}(\delta\cdot\Omega)\le\det\operatorname{Im}(\Omega)
\quad\text{for every }\delta\in\operatorname{Sp}_{2g}(\mathbb Z).
$$

Finiteness concerns the determinant values, not the orbit points.

## Depends on

- [The Siegel upper half space](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/upper-half-space.md)
- [The integral symplectic group](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/sp.md)
- [The fractional linear transformation](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/smul.md)
- [maximal determinant of the imaginary part (S. 1)](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/siegel-s1.md).

## Proof depends on

- [The action of the symplectic group on the Siegel upper half space](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/smul-properties-of-mem-sp.md)
- [The determinant of the imaginary part after the action](../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/det-map-im-smul.md)
- [Factorization of a positive definite matrix as a Gram matrix](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/exists-eq-transpose-mul-self.md)
- [The Gram determinant as a sum of squared minors](../../../LinearAlgebra/determinants-and-matrix-identities/compound/gram-det-eq-sum-minors.md)
- [The Cauchy–Binet formula](../../../LinearAlgebra/determinants-and-matrix-identities/compound/det-mul-eq-sum-minors.md)
- For the bottom blocks $C,D$ of a symplectic matrix one has $CD^{\mathsf T}=DC^{\mathsf T}$, by the symplectic identity with the factors transposed in reverse order.
- A real symmetric positive definite matrix has positive determinant. Its inverse is positive definite.
- A bounded set of integer tuples of a fixed finite length is finite.

## Expansion

Check the action and the numbering of the reduction conditions against the source. Put $R=(C\ D)$ and $Z=C\tau+D$. The imaginary part of $ZY^{-1}\overline Z^{\mathsf T}$ vanishes by the block identity. The remaining matrix is $RHR^{\mathsf T}$ for the positive definite form

$$
H[(c,d)]=cYc^{\mathsf T}+(cX+d)Y^{-1}(cX+d)^{\mathsf T}
$$

on pairs of real row vectors. Its Gram determinant is the reciprocal of the transformed height $\det\operatorname{Im}(\gamma\cdot\tau)$. Factor $H=PP^{\mathsf T}$ and bound the maximal minors of $RP$ by the Gram identity. Apply Cauchy–Binet to $(RP)P^{-1}$ to bound the integral minors of $R$, then to $RP$ to recover the determinant from those minors. Take $a=\det Y$ to obtain a maximum.

## Sources

- J.-H. Yang, *Theory of the Siegel Modular Variety*, arXiv:0706.4268v2, for the reduction conditions.
