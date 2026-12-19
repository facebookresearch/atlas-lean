# Improved smoothing property of a symmetric smoother

A symmetric smoother that does not overshoot the operator and is bounded by a multiple of its spectral radius damps the residual of $m$ smoothing steps by a factor $1/(2m)$, measured against the energy that the smoothing removes.

Let $V \ne \{0\}$ be a finite-dimensional real inner-product space with inner product $(\cdot, \cdot)$ and norm $\|\cdot\|$, let $A : V \to V$ be symmetric positive definite for $(\cdot, \cdot)$ with largest eigenvalue $\rho_A$, and write $(u, v)_A = (Au, v)$ and $\|u\|_A^2 = (u, u)_A$. Let $R : V \to V$ be nonsingular and symmetric for $(\cdot, \cdot)$, with smoothing operator $S = I - RA$. Assume:

1. $(Av, v) \le (R^{-1} v, v)$ for all $v \in V$;
2. there is a constant $c_s > 0$ such that $(R^{-1} v, v) \le c_s \rho_A (v, v)$ for all $v \in V$.

Then for every integer $m \ge 1$ and every $v \in V$,

$$
\|A S^m v\|^2 \le \frac{c_s \rho_A}{2m} \bigl((I - S^{2m}) v, v\bigr)_A ,
\qquad\text{where}\qquad
\bigl((I - S^{2m}) v, v\bigr)_A = \|v\|_A^2 - \|S^m v\|_A^2 .
$$

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Hackbusch smoothing and approximation properties for two-grid multigrid](hackbusch-smoothing-and-approximation-properties.md): the smoothing property in matrix norms.
- [Weighted Jacobi smoothing for the one-dimensional model problem](../weighted-jacobi-smoothing-for-the-one-dimensional-model-problem.md)

## Sources

- L. Chen, *Recursive proofs for multigrid methods*, lecture notes, University of California, Irvine, dated 20 February 2014 and updated 6 May 2018, §2.3, the norm $\|u\|_{A^2} = \|Au\|$, p. 6; §3.2, assumptions (R) and $(S_\rho)$ and the form (11) of $(S_\rho)$, pp. 7–8; §3.3, Lemma 3.5 (improved smoothing property, inequality (19)) and its proof, and the identity for $((I - S^{2m}) v, v)_A$ after it, p. 9. <https://www.math.uci.edu/~chenlong/226/MGRecrusiveProof.pdf>
