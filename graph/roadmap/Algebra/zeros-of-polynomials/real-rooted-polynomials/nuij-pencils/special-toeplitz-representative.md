# A special symmetric Toeplitz representative for a universal Nuij pencil

**Proposition (Kurdyka–Paunescu, §3.1, Proposition 3.2, arXiv v1, pp. 7–8; existence part).** Let $d\ge 1$ be an integer and let $a_1,\ldots,a_d$ be real. For each list of real numbers $\rho_1,\ldots,\rho_d$, set $p(z)=\prod_{i=1}^d(z-\rho_i)$ and $D=\operatorname{diag}(-\rho_1,\ldots,-\rho_d)$. Suppose a single real symmetric $d\times d$ matrix $A$ satisfies the following identity for every such list and all real $z$ and $s$:

$$
\det(zI_d+D+sA)=p(z)+\sum_{k=1}^d a_k s^k p^{(k)}(z).
$$

Here $I_d$ is the identity matrix and $p^{(k)}$ is the $k$th derivative. Then there are real numbers $\alpha,\beta$ such that the special symmetric Toeplitz $d\times d$ matrix with every diagonal entry equal to $\alpha$ and every off-diagonal entry equal to $\beta$ can replace $A$ in the same identity for every list of roots and all real $z$ and $s$.

## Depends on

- [Symmetric Toeplitz matrix](../../../../LinearAlgebra/special-matrices/toeplitz-block-and-offset-diagonal-means-sample-correlation/toeplitz-matrices/is-symmetric-toeplitz-matrix.md), with the additional requirement that all off-diagonal entries have a single common value.

## Proof depends on

- [Equal principal minors of a universal Nuij matrix](equal-principal-minors.md), in particular for the comparison of order-three minors when $d\ge 3$.
- [Equal off-diagonal magnitudes in a universal Nuij matrix](equal-off-diagonal-magnitudes.md), to reduce the off-diagonal entries of nonzero magnitude to sign choices.

## Sources

- Krzysztof Kurdyka and Laurentiu Paunescu, *Nuij type pencils of hyperbolic polynomials*, Canadian Mathematical Bulletin **60** (2017), no. 3, 561–570. [arXiv:1504.03665v1](https://arxiv.org/abs/1504.03665v1), §3, p. 6 for the negative-root diagonal convention; §3.1, Proposition 3.2 and its proof, including (3.1), (3.3), and (3.4), pp. 7–8.
