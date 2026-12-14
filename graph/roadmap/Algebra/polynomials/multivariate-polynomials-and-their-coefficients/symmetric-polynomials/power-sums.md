# Power-sum polynomials

For a finite set $S$ of variables over a commutative semiring $R$ with identity and a
nonnegative integer $k$, the **power-sum polynomial** $p_k$ is

$$
p_k=\sum_{i\in S}X_i^k.
$$

In degree zero every summand is $1$, so $p_0$ is the cardinality of $S$ viewed as a
constant in $R$.

## Sources

- Keith Conrad, [*Symmetric Polynomials*](https://kconrad.math.uconn.edu/blurbs/galoistheory/symmfunction.pdf), PDF of August 22, 2023, §3, paragraph following Remark 3.4, p. 10 (positive exponents over a field).
- Pinned formal statement: [MvPolynomial.psum](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/MvPolynomial/Symmetric/Defs.lean#L350 "MvPolynomial.psum").
