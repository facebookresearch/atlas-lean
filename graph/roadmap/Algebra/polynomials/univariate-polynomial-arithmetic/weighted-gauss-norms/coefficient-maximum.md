# The weighted Gauss value of a polynomial

Let $R$ be a semiring with identity, $v:R\to\mathbb R$ any function and $c\in\mathbb R$. For $p=\sum_i a_i X^i$, let $S(p)=\{i\in\mathbb N:a_i\ne0\}$. The weighted Gauss value is

$$
G_c(p)=\begin{cases}
0,&S(p)=\varnothing,\\
\max_{i\in S(p)} v(a_i)c^i,&S(p)\ne\varnothing.
\end{cases}
$$

Only the support enters the maximum. This definition imposes no sign condition on $c$ or on $v$, and it does not assert the norm axioms.

## Remarks

For formal series, see [The weighted coefficient supremum of a formal series](https://github.com/facebookresearch/atlas-lean/blob/41d18fe58fe1771f8119f1bfee724062bb7dc0d4/graph/roadmap/RingTheory/formal-power-series/majorants-convergence-and-coefficient-bounds/gauss-norms-of-formal-power-series/weighted-supremum.md).

## Sources

- William Cherry, [*Lectures on Non-Archimedean Function Theory*](https://arxiv.org/pdf/0909.4509v1), arXiv:0909.4509v1 (24 September 2009), §2.2, pp. 13–14, for the coefficient formula with a nonnegative radius and a non-Archimedean absolute value, restricted here to polynomials. Arbitrary real weights and arbitrary coefficient functions are the pinned definition.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.gaussNorm](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/GaussNorm.lean#L55 "Polynomial.gaussNorm").
