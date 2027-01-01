# Quadratic-time lower bound for computing self-attention

Assuming the Strong Exponential Time Hypothesis, exact or entrywise multiplicatively approximate dot-product self-attention needs nearly quadratic time once the query dimension grows faster than $\log n$, while for polynomial attention scores of fixed degree the number of arithmetic operations is linear in $n$ when the dimensions are fixed.

**Theorem (fine-grained complexity of self-attention).** Let $Q, V$ be real matrices with $n$ rows, queries of dimension $d_q$ and values of dimension $d_v$, let $S_{ij} = f(Q_i, Q_j)$ for a score function $f$, and let $Y = h(S) V \in \mathbb{R}^{n \times d_v}$, where $h$ is either the identity or row-wise normalization $h(M)_{ij} = M_{ij} / \sum_k M_{ik}$. Inputs are given with entries of polynomially bounded bit length, as in the reductions of the source. A matrix $\hat Y$ is

- exact if $\hat Y = Y$;
- a multiplicative $\mu$-approximation, for a fixed $0 \le \mu < 1$, if $|\hat Y_{ij} - Y_{ij}| \le \mu |Y_{ij}|$ for all $i, j$;
- an additive $\mu$-approximation if $|\hat Y_{ij} - Y_{ij}| \le \mu$ for all $i, j$.

Assume the Strong Exponential Time Hypothesis, and let $\varepsilon > 0$ and $d_q = \omega(\log n)$.

1. For $f(Q_i, Q_j) = e^{Q_i^\top Q_j}$ and $h$ the identity, computing an exact, multiplicatively approximate or additively approximate $\hat Y$ requires time $\Omega(n^{2 - \varepsilon})$.
2. For $f(Q_i, Q_j) = e^{Q_i^\top Q_j}$ and $h$ the row-wise normalization (softmax attention), computing an exact or multiplicatively approximate $\hat Y$ requires time $\Omega(n^{2 - \varepsilon})$.

In contrast, if $f(Q_i, K_j)$ is a polynomial of degree $p$ in $Q_i^\top K_j$, then for fixed $p$ the product $S V$ can be computed exactly with $O(n \, d_q^{\,p} \, d_v)$ arithmetic operations, and so can $h(S) V$ for the row-wise normalization whenever every row sum $\sum_k S_{ik}$ is nonzero (otherwise the normalization is undefined, as for $f(s) = s$ and $Q = 0$).

## Expansion

The lower bounds reduce from the threshold vector product problem: the queries encode two sets of Boolean vectors as gadgets, a suitable value matrix sums the scores of the pairs, and an algorithm that meets the stated accuracy in time $O(n^{2-\varepsilon})$ for some $\varepsilon > 0$ would decide in truly subquadratic time whether some pair has large inner product, contradicting the hypothesis for dimension $\omega(\log n)$. The upper bound expands $(Q_i^\top K_j)^z$ as an inner product of tensor powers, so $S V$ factors through $n \times d_q^{\,z}$ matrices. Pages needed: the Strong Exponential Time Hypothesis and the threshold vector product problem, the vector gadgets, and the tensor-power factorization of polynomial kernels.

## Depends on

- [Exponential Time Hypothesis and Strong Exponential Time Hypothesis](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md)

## Proof depends on

- [Exponential Time Hypothesis and Strong Exponential Time Hypothesis](../../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/exponential-time-hypothesis-and-strong.md)

## Sources

- F. Duman Keles, P. M. Wijewardena and C. Hegde, *On the computational complexity of self-attention*, Proceedings of the 34th International Conference on Algorithmic Learning Theory (ALT 2023), PMLR 201, 597-619, 2023; numbering of arXiv:2209.04881v1, Theorems 1, 2 and 5. <https://arxiv.org/abs/2209.04881v1>
