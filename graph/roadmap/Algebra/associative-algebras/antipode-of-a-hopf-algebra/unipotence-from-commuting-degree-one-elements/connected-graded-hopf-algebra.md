# Connected graded Hopf algebra

Let $H$ be a Hopf algebra over a commutative ring $k$ with identity. A connected grading on $H$ is an internal direct sum $H=\bigoplus_{i\ge 0}H_i$ of $k$-submodules indexed by the nonnegative integers, with the following properties:

- The unit map identifies $k$ with $H_0$, and $ab\in H_{i+j}$ for $a\in H_i$ and $b\in H_j$.
- For every $n\ge 0$ the coproduct $\Delta$ sends $H_n$ into the sum of the images of $H_i\otimes_k H_j$ in $H\otimes_k H$ for $i+j=n$. The maps into the tensor product are induced by inclusion.
- The counit $\varepsilon:H\to k$ vanishes on $H_n$ for $n>0$.

The grading uses ordinary tensor multiplication: $(a\otimes b)(c\otimes d)=ac\otimes bd$ for $a,b,c,d\in H$, without a sign.

## Depends on

- [Commutative ring with identity](../../../rings-and-fields/commutative-ring-with-identity.md)
- [Hopf algebra over a commutative semiring](hopf-algebra.md)
- [Submodule](../../../modules/submodule.md)
- [Linear map](../../../modules/linear-map.md)

## Sources

- D. Grinberg, [*On the square of the antipode in a connected filtered Hopf algebra*](https://arxiv.org/pdf/2109.02101v3), *Communications in Mathematics* **31** (2023), no. 1, §1, pp. 304–305; §2.4, p. 312; proof of (60), p. 328.
