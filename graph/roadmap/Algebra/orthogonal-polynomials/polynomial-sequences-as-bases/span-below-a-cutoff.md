# The first polynomials span the part below a degree cutoff

Let $R$ be a unital ring, not necessarily commutative. Let $(P_n)_{n\ge0}$ be a sequence in $R[X]$ with $\deg(P_n)=n$, where $X$ is central. Fix $m\in\mathbb N$. Assume that the leading coefficient of $P_i$ is a unit of $R$ for each $i<m$. Then

$$\operatorname{span}_R\{P_i:i<m\}=\{f\in R[X]:\deg(f)<m\}.$$

The span is the left $R$-span. No leading coefficient at or beyond the cutoff is constrained. At $m=0$ the span of the empty family is the zero submodule; the zero polynomial has degree $-\infty$.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.Sequence.span_degreeLT](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/Sequence.lean#L87 "Polynomial.Sequence.span_degreeLT").
