# Effective error budget for Shor factoring

How many independent rounds, chosen from the input $N$ alone, suffice to find a factor
when the Fourier transform is approximate? The target is a success probability of at least
$2/3$ for every integer $N>1$, counting a proper divisor greater than $1$ as success on a
composite input and $0$ as success on a prime input.

## Expansion

1. For odd composite $N$ with at least two distinct prime factors, give a positive $\tau(N)$
   computable from the binary expansion of $N$ alone, of order $1/\log\log N$, bounding
   $\varphi(r)/r$ from below for every integer $3\le r<N$, where $\varphi$ is Euler's totient.
2. For odd $N\ge3$, the power of two $q$ in $[N^2,2N^2)$ equals $2^m$ with
   $m=\lfloor\log_2(2N^2)\rfloor$, so
   [First-register peak probability for modular order finding](first-register-peak.md)
   bounds each nearest peak by $4/(\pi^2 r)$. Show that an exact run with a unit $x$ of
   order $r$ recovers $r$ with probability at least $c_0\varphi(r)/r$ for $c_0=4/\pi^2$,
   summing over the $\varphi(r)$ values of $k$ coprime to $r$ and recovering $k/r$ by
   continued fractions, and handle $r=1,2$ explicitly.
3. Bound the loss $\delta(N)$ in the probability of recovering the order, uniformly over the
   unit, by controlling the measurement of the whole success event after all gate replacements,
   including the approximate Fourier transform.
4. For a fresh uniform unit in each round, justify a success bound
   $p(N)\ge(c_0\tau(N)-\delta(N))/2$ using the probability of at least $1/2$ that $r$ is even
   and $x^{r/2}\not\equiv-1\pmod N$.
5. Under $\delta(N)\le c_0\tau(N)/4$, verify the proposed failure bound $e^{-3/2}<0.224$
   for $\lceil 4/(c_0\tau(N))\rceil$ independent rounds and account for any further error
   within $1/3-e^{-3/2}$.
6. Give the classical checks for candidate orders and factors, the branches for primes,
   even inputs and prime powers, and any trial division or table procedure used for small
   inputs; show that these steps introduce no further error.

## Depends on

- [Euler's totient function](../../../NumberTheory/arithmetic-functions/divisor-totient-functions/euler-totient.md)
- [Order of an element of a group](../../../GroupTheory/orders-and-spectra/element-orders/order-of-an-element.md)
- [Quantum Fourier transform matrix](../../../QuantumInformation/quantum-operations/quantum-fourier-transform/qft-matrix.md)
- [Probability of a measurement outcome](../shor-s-order-finding-algorithm/outcome-prob.md)
- [Approximate quantum Fourier transform with Gaussian-rational gates](../approximate-quantum-fourier-transform-with-gaussian-rational-gates.md)
- [Independent random variables](../../../Probability/foundations/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Totient ratios between consecutive primorials](totient-comparison.md)
- [First-register peak probability for modular order finding](first-register-peak.md)
- [Shor period finding: outcome distribution and order recovery](../shor-period-finding-outcome-distribution-and-order-recovery.md)
- [Error budget for projected measurements of unitary circuits](../shor-s-order-finding-algorithm/fourier-transforms-block-encodings-and-error-budgets/unitary-error-budgets/norm-inner-circuit-conj-sub-le.md)
- [Lower bound on the units that give a factor in Shor's reduction, as a statement](../shor-s-reduction-of-factoring-to-order-finding/card-units-good-for-factoring-ge.md)
- [Shor's order-to-factor reduction](../shor-s-reduction-of-factoring-to-order-finding/gcd-factor-of-order.md)

## Related topics

- [Repetition of Shor's exact order-finding experiment](exact-repetition.md) keeps the unit fixed.
- [BQP error reduction](../../../TheoryOfComputation/randomized-and-quantum-complexity/bqp-error-reduction.md) uses a majority vote for a decision problem.
- [Shor factoring](../../../QuantumInformation/not-yet-classified/part-01/shor-factoring/shor-factoring.md) gives the target input and output convention.

## Sources

- P. W. Shor, *Polynomial-Time Algorithms for Prime Factorization and Discrete Logarithms on a Quantum Computer*,
  [arXiv:quant-ph/9508027v2](https://arxiv.org/pdf/quant-ph/9508027v2), §4, p. 15 (Shor credits
  Coppersmith with a transform that omits small phase rotations and still suffices for factoring,
  without quantifying the loss in success probability), and §5, pp. 15–19 (sketch of the good-unit
  bound for odd inputs that are not prime powers and analysis of exact order finding, not the proposed
  finite error budget). Journal edition: SIAM J. Comput. 26 (1997), 1484–1509 (not read; unverified).
