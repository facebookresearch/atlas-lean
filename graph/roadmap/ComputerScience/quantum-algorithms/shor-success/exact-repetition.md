# Repetition of Shor's exact order-finding experiment

Fix a real failure tolerance $0 < \eta < 1$. There are a constant $C_\eta > 0$ and an integer
$N_0 \ge 2$ with the following property. For every integer $N \ge N_0$ and every unit $x$
modulo $N$ of multiplicative order $r \ge 3$, take the power of two $q$ with $N^2 \le q < 2N^2$.

In each run apply the exact Fourier transform $A_q$ to the first register of
$q^{-1/2}\sum_{a=0}^{q-1}|a\rangle |x^a \bmod N\rangle$ and measure in the computational basis.
For first-register reading $c$, use continued fractions to look for a reduced fraction with
positive denominator less than $N$ within $1/(2q)$ of $c/q$, endpoints included.
Count a run as successful if the search returns a fraction with denominator $r$.

With $x$ fixed, the probability of at least one success in
$\lceil C_\eta \log\log r\rceil$ independent runs is at least $1-\eta$.
The logarithms are natural. The run count is in terms of the unknown order, not a stopping
rule based on $N$.

## Depends on

- [Order of an element of a group](../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Shor's state before the Fourier transform](../shor-s-order-finding-algorithm/period-state.md)
- [Quantum Fourier transform matrix](../../../QuantumInformation/quantum-operations/quantum-fourier-transform/qft-matrix.md)
- [Shor's state after the Fourier transform](../shor-s-order-finding-algorithm/transformed-state.md)
- [Probability of a measurement outcome](../shor-s-order-finding-algorithm/outcome-prob.md)
- [Independent random variables](../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Shor period finding: outcome distribution and order recovery](../shor-period-finding-outcome-distribution-and-order-recovery.md)
- [Uniqueness of the fraction recovered in Shor's algorithm](../shor-s-order-finding-algorithm/eq-of-abs-sub-le-of-lt.md)
- [Continued fractions recover the fraction in Shor's algorithm](../shor-s-order-finding-algorithm/exists-convergent-eq-of-abs-sub-le.md)
- [Lower bound for Euler's function and upper bound for the sum of divisors](../../../NumberTheory/arithmetic-functions/divisor-totient-functions/part-01/euler-s-function-and-divisor-sums-along-linear-r/totient-div-gg-and-sigma-div-ll-log-log.md)

## Sources

- P. W. Shor, *Polynomial-Time Algorithms for Prime Factorization and Discrete Logarithms on a Quantum Computer*,
  [arXiv:quant-ph/9508027v2](https://arxiv.org/pdf/quant-ph/9508027v2), §5, pp. 16–19,
  (5.2)–(5.5), (5.11)–(5.13) and the count on p. 19: the single-run lower bound is
  $\varphi(r)/(3r)$ for sufficiently large $N$, with $\varphi$ Euler's totient, and the
  repetition estimate is $O(\log\log r)$ for fixed high success probability.
  Journal edition: SIAM J. Comput. 26 (1997), 1484–1509 (not read; unverified).
- For the totient estimate Shor cites G. H. Hardy and E. M. Wright, *An Introduction to the
  Theory of Numbers*, 5th ed., Oxford University Press, 1979, Theorem 328 (not read; unverified).
