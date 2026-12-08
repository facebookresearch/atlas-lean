# Shor's order-finding algorithm

Shor's algorithm finds the multiplicative order $r$ of $x$ modulo $n$. It prepares a uniform superposition over $a < q$, where $q$ is a power of two with $n^2 \le q < 2n^2$, computes $x^a \bmod n$ into a second register, applies the quantum Fourier transform on $q$ states and observes an integer $c$. With probability bounded below, $c/q$ lies within $1/(2q)$ of a fraction $d/r$. The classical post-processing recovers $d/r$ in lowest terms as a convergent of the continued fraction of $c/q$ (P. W. Shor, SIAM J. Comput. 26 (1997), Section 5). The statements below concern this post-processing step; the probability of a good outcome $c$ is bounded separately in Shor's equations (5.5)–(5.11).

- [Fourier transforms, block encodings and error budgets](fourier-transforms-block-encodings-and-error-budgets/README.md)
- [Counting good outcomes of Shor period finding](counting-good-outcomes-of-shor-period-finding.md)
- [Uniqueness of the fraction recovered in Shor's algorithm](eq-of-abs-sub-le-of-lt.md)
- [Probability-one complete factoring with a fixed finite quantum gate set](exact-factoring-over-a-fixed-gate-set.md)
- [Continued fractions recover the fraction in Shor's algorithm](exists-convergent-eq-of-abs-sub-le.md)
- [Outcome distribution of Shor period finding when the order divides q](outcome-distribution-of-shor-period-finding-when-the-order-divides-q.md)
- [Probability of a measurement outcome](outcome-prob.md)
- [Shor's state before the Fourier transform](period-state.md)
- [Reduced amplitude of an outcome](reduced-amp.md)
- [Shor per-outcome probability bound (asymptotic source form)](shor-per-outcome-probability-bound.md)
- [Shor period finding: outcome distribution and order recovery](shor-period-finding-outcome-distribution-and-order-recovery.md)
- [Shor success budget after approximation and repetition](shor-success-budget-after-approximation-and-repetition.md)
- [Shor's state after the Fourier transform](transformed-state.md)
