# Counting form of Minkowski's first theorem

Let $M$ be a [finitely generated](../../../RingTheory/modules/finitely-generated-module.md) $\mathbb{Z}$-module with a norm $\lVert\cdot\rVert$ on
$M_{\mathbb{R}}=M\otimes_{\mathbb{Z}}\mathbb{R}$, and put $r=\operatorname{rk}M$.
Let $M_{\mathrm{tor}}$ be its torsion [subgroup](../../../GroupTheory/group-basics/subgroup.md) and $M_{\mathrm{free}}$ its image in
$M_{\mathbb{R}}$. Define

$$
B(M)=\{x\in M_{\mathbb{R}}:\lVert x\rVert<1\},\qquad
h^0(M)=\log\#\{m\in M:\lVert m\rVert<1\}.
$$

Here the norm of $m$ is the norm of its image in $M_{\mathbb{R}}$. For $r>0$, put

$$
\chi(M)=\log\frac{\operatorname{vol}(B(M))}
{\operatorname{vol}(M_{\mathbb{R}}/M_{\mathrm{free}})}
+\log\#M_{\mathrm{tor}},
$$

using the same [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md) in the numerator and denominator; for torsion $M$, put
$\chi(M)=\log\#M_{\mathrm{tor}}$. Then

$$
h^0(M)\ge\chi(M)-r\log 2.
$$

## Depends on

- [Finitely generated module](../../../RingTheory/modules/finitely-generated-module.md)
- [Subgroup](../../../GroupTheory/group-basics/subgroup.md)
- [Haar measure](../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Proof depends on

- [Minkowski's convex body theorem](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/minkowski-convex-body-theorem.md)
- [Normed vector space](../../../Analysis/banach-spaces/normed-spaces/normed-space.md)

## Expansion

- Prove that $\#(\Gamma\cap B)\ge \operatorname{vol}(B)/(2^r\operatorname{covol}(\Gamma))$ for a full lattice $\Gamma$ in an $r$-dimensional real [normed vector space](../../../Analysis/banach-spaces/normed-spaces/normed-space.md) with open unit ball $B$, where $\operatorname{covol}(\Gamma)$ is the volume of a fundamental domain measured using the same Haar measure as $\operatorname{vol}(B)$ (used without proof in Yuan, 2012, arXiv:math/0612424v2, proof of Proposition 2.6 (1))

## Sources

X. Yuan, Big line bundles over arithmetic varieties, Invent. Math. 173, 603–649, 2008, [arXiv:math/0612424v2](https://arxiv.org/abs/math/0612424v2): §2, normed modules and Proposition 2.6 (1), arXiv p. 13.
- Yuan, arXiv:math/0612424v2 (2012), read; published as the work cited above.

