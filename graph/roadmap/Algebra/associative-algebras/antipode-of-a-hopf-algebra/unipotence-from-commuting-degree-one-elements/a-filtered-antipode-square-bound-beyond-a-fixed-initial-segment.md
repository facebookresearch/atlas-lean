# A filtered antipode square bound beyond a fixed initial segment

Let $H$ be a connected filtered Hopf algebra over a commutative ring $k$ with identity. Write $S$ for the antipode and $\Delta$ for the coproduct. The increasing filtration by $k$-submodules $H_{\le u}$, indexed by integers $u\ge 0$, exhausts $H$. The unit map identifies $k$ with $H_{\le 0}$. For nonnegative integers $i,j,u$ the filtration satisfies

$$
H_{\le i}H_{\le j}\subseteq H_{\le i+j},\qquad
\Delta(H_{\le u})\subseteq\sum_{i+j\le u} H_{\le i}\otimes_k H_{\le j}.
$$

The tensor summands denote images in $H\otimes_k H$ under the maps induced by inclusion. Write $\operatorname{Prim}H$ for the elements $x$ with $\Delta(x)=1_H\otimes x+x\otimes 1_H$.

Set $D=\mathrm{id}_H-S\circ S$, with powers denoting iteration. Suppose $D(H_{\le p})=0$ for an integer $p\ge 1$. For each integer $u>p$,

$$
D^{u-p}(H_{\le u})\subseteq\operatorname{Prim}H,\qquad
((\mathrm{id}_H+S)\circ D^{u-p})(H_{\le u})=0.
$$

For each integer $u\ge p$,

$$
D^{u-p+1}(H_{\le u})=0.
$$

## Depends on

- [Hopf algebra over a commutative semiring](hopf-algebra.md)
- [Submodule](../../../modules/submodule.md)
- [Difference between the identity and the antipode square](antipode-square-difference.md)
- [Coproduct criterion for primitive elements](primitive-coproduct-criterion.md)

## Proof depends on

- [The antipode square preserves the coalgebra structure](the-antipode-square-preserves-the-coalgebra-structure.md)
- [The antipode fixes the unit](antipode-fixes-unit.md)
- [The antipode negates primitive elements](antipode-negates-primitives.md)
- [The antipode square fixes primitive elements](antipode-square-fixes-primitives.md)

## Sources

- D. Grinberg, [*On the square of the antipode in a connected filtered Hopf algebra*](https://arxiv.org/pdf/2109.02101v3), *Communications in Mathematics* **31** (2023), no. 1, Corollary 2.13, pp. 311–312, and proof, pp. 325–326; Corollary 2.5, pp. 308–309 (not read; unverified).
