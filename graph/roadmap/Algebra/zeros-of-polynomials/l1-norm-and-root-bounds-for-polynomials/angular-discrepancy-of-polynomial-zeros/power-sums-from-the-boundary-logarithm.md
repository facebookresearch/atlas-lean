# Power sums from the boundary logarithm

Let $P(z)=\prod_{j=1}^N(z-e^{i\theta_j})$, with $N\ge1$ and $\theta_j\in\mathbb R$, allowing repetitions. For each nonzero integer $k$,

$$
\sum_{j=1}^N e^{ik\theta_j}=-\frac{|k|}{\pi}\int_0^{2\pi}e^{ikt}\log|P(e^{it})|\,dt.
$$

The logarithm in the integral is the ordinary real logarithm of the modulus, not its positive part. Assign it value zero at the finitely many root angles.

## Depends on

- [Polynomials in one variable over a semiring](../../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)
- [Sum root Multiplicity eq nat Degree](../../../../Analysis/complex-analysis/cauchy-theory/meromorphic-functions-on-the-riemann-sphere/sum-root-multiplicity-eq-nat-degree.md)
- [Fourier characters of the circle of length 2π at real points](../../../../Analysis/harmonic-analysis/fourier-series/convergence-of-fourier-series/fourier-coe-two-pi.md)
- [Real logarithm](../../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md)

## Proof depends on

- [Orthonormality of the circle characters](../../../../Analysis/harmonic-analysis/fourier-series/fourier-basis-of-the-circle/orthonormal.md)
- Integrability of the logarithmic singularity, translation of a periodic integral and addition of logarithms away from the roots.
- Integration by parts away from the endpoints and the finite cosine expansion of $\sin(kx)/\sin(x/2)$ for $k>0$.

## Expansion

First evaluate the integral for one root using translation and reflection, reducing to positive $k$. Control the endpoint terms for integration by parts with $\log(2\sin(x/2))$ on the open period. Use cosine orthogonality in (6), then sum over the roots, keeping all multiplicities and the sign of the Fourier exponent.

## Sources

- K. Soundararajan, [*Equidistribution of Zeros of Polynomials*](https://arxiv.org/pdf/1802.06506v1), §4, Lemma 4, (3) and (5)–(6), pp. 6–7. The [arXiv listing](https://arxiv.org/abs/1802.06506v1) states the paper was to appear in the *American Mathematical Monthly* (arXiv:1802.06506v1, listing read 19 December 2026).
- Mathlib: [circleIntegrable_log_norm_sub_const](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Integrability/Log.lean#L175 "circleIntegrable_log_norm_sub_const") for each linear factor.
