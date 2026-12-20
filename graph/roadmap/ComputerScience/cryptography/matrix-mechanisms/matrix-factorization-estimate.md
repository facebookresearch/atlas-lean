# The estimate from a matrix factorization

Let $A$ be a real $n\times n$ matrix of [rank](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Matrix/Rank.lean#L133 "Matrix.rank") $n$. Fix a factorization $A=BC$, with $B$ of size $n\times k$ and $C$ of size $k\times n$, where $n,k\ge 1$. For an input $G\in\mathbb R^{n\times d}$, $d\ge 1$, draw $Z\in\mathbb R^{k\times d}$ from a fixed noise distribution. The matrix-factorization estimate of $AG$ is

$$
\widehat{AG}=B(CG+Z).
$$

The noise is added to the measurements $CG$, before the [multiplication](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Data/Matrix/Mul.lean#L307 "Matrix.mul_apply") by $B$. This formula specifies the estimate, not a privacy guarantee for an arbitrary noise law.

For background on the factors and the noise law, see [matrix algebra](../../../LinearAlgebra/matrix-algebra/README.md) and [measurable spaces of matrices](../../../MeasureTheory/measurable-spaces/measurable-spaces-of-matrices/README.md).

## Depends on

No additional prerequisites beyond the matrix rank and multiplication linked above.

## Proof depends on

None: this is the definition of the estimate.

## Sources

- S. Denisov, H. B. McMahan, K. Rush, A. Smith and A. Thakurta, [Improved Differential Privacy for SGD via Optimal Private Linear Operators on Adaptive Streams](https://proceedings.neurips.cc/paper_files/paper/2022/hash/271ec4d1a9ff5e6b81a6e21d38b1ba96-Abstract-Conference.html), NeurIPS 2022, §1, p. 2, equation (1) and the paragraph following it ([arXiv:2202.08312v3](https://arxiv.org/abs/2202.08312v3)).
