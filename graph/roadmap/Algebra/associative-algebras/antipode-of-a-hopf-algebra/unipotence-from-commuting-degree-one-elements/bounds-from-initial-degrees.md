# Bounds from an initial range of fixed degrees

Let $k$ be a commutative ring with identity and $H=\bigoplus_{i\ge 0}H_i$ a connected graded Hopf algebra over $k$, with antipode $S$. Set $D=\mathrm{id}_H-S\circ S$ and $H_{\le u}=\bigoplus_{i=0}^{u} H_i$. Powers of $D$ denote iteration. Write $\operatorname{Prim}H$ for the elements $x\in H$ whose coproduct is $\Delta(x)=1_H\otimes x+x\otimes 1_H$ in $H\otimes_k H$, with $1_H$ the unit.

Let $p\ge 1$ be an integer. Suppose $D$ vanishes on $H_i$ for all $2\le i\le p$ (no conditions when $p=1$). For every integer $u>p$,

$$
D^{u-p}(H_{\le u})\subseteq\operatorname{Prim}H,\qquad
((\mathrm{id}_H+S)\circ D^{u-p})(H_{\le u})=0.
$$

For every integer $u\ge p$,

$$
D^{u-p+1}(H_{\le u})=0.
$$

## Depends on

- [Connected graded Hopf algebra](connected-graded-hopf-algebra.md)
- [Difference between the identity and the antipode square](antipode-square-difference.md)
- [Partial sums of the Hopf algebra grading](partial-sums-of-the-grading.md)
- [Coproduct criterion for primitive elements](primitive-coproduct-criterion.md)

## Proof depends on

- [Elements of degree one are primitive](degree-one-is-primitive.md)
- [The antipode fixes the unit](antipode-fixes-unit.md)
- [The antipode square fixes primitive elements](antipode-square-fixes-primitives.md)
- [The antipode negates primitive elements](antipode-negates-primitives.md)
- [Comultiplication of the antipode](../comultiplication-of-the-antipode/comul-antipode.md)

## Expansion

Separate the bound for connected filtered Hopf algebras under $D(H_{\le p})=0$ (Corollary 2.13) from the passage to the grading filtration and the initial vanishing statement (60). The filtered bound uses the estimate for commuting coalgebra maps in Corollary 2.5, with the identity and $S^2$ as maps, and the coalgebra property of $S^2$ in Lemma 2.12(a), p. 311.

## Sources

- D. Grinberg, [*On the square of the antipode in a connected filtered Hopf algebra*](https://arxiv.org/pdf/2109.02101v3), *Communications in Mathematics* **31** (2023), no. 1, Corollary 2.16, (27)–(30), p. 313, and proof, p. 328; Corollary 2.13, pp. 311–312, and proof, pp. 325–326; Corollary 2.5, pp. 308–309.
