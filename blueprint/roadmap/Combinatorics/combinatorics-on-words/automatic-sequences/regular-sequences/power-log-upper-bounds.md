# Power-logarithmic upper bounds for regular sequences are undecidable

Fix an integer $k\ge 2$, a real $\sigma$, and a nonnegative integer $\ell$. Suppose $k^\sigma$ is algebraic, and let $S$ be a subring of the real algebraic numbers containing $\mathbb Q$ and $k^\sigma$. No algorithm decides whether a $k$-regular sequence $f$ given by a finite representation over $S$ satisfies

$$
f(n)\le C\,n^\sigma(\log n)^\ell\qquad\text{for all }n\ge N
$$

for some $C>0$ and $N\ge 2$. This is the one-sided upper-bound convention of §3. Unlike the lower-bound corollary, this result includes $(\sigma,\ell)=(0,0)$.

## Depends on

- [Regular sequences over a ring](k-regular-sequences-over-a-ring.md)
- [Decidability by multi-stack machines](../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Boundedness of a regular sequence is undecidable](undecidable-boundedness.md)
- [A Jordan block realizes power-logarithmic growth](jordan-growth-scale.md)
- [Effective sums and products of regular sequences](pointwise-operations.md)

## Proof outline

Write $H(n)=n^\sigma(\log n)^\ell$ and take the regular sequence $h$ that is eventually positive and between two positive constant multiples of $H$. Multiplication by $h$ turns an eventual constant upper bound on $g$ into an eventual upper bound of order $H$ on $gh$, and division by $h$ gives the converse. To test boundedness in absolute value for a signed $g$, apply the proposed upper-bound test to both $gh$ and $-gh$. Both answers are yes exactly when $g$ is bounded; finitely many initial terms do not affect the answer.

## Sources

- Daniel Krenn and Jeffrey Shallit, “Decidability and $k$-regular sequences”, *Theoretical Computer Science* 907 (2022), 34–44, [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §3, Corollary E and its proof, using Theorem D and Remark 3.1.
