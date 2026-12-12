# Star discrepancy

Let $d, n \ge 1$ and let $x_1, \dots, x_n \in [0,1]^d$. For $a = (a_1, \dots, a_d) \in [0,1]^d$ write $[0, a) = \prod_{j=1}^d [0, a_j)$ for the *anchored box* with opposite corner $a$. The *local discrepancy* is

$$\delta(a) = \delta(a; x_1, \dots, x_n) = \frac1n \#\{1 \le i \le n : x_i \in [0, a)\} - \prod_{j=1}^d a_j,$$

the fraction of points in the box minus its volume. The *star discrepancy* is

$$D_n^* = D_n^*(x_1, \dots, x_n) = \sup_{a \in [0,1]^d} |\delta(a; x_1, \dots, x_n)|.$$

Thus $0 \le D_n^* \le 1$. It is small when every anchored box receives close to its share of the points according to volume. For $d = 1$, using $D_n^*$ as the test statistic for uniformity gives the two-sided Kolmogorov test.

An infinite sequence $x_1,x_2,\dots \in [0,1]^d$ is *uniformly distributed* if $n^{-1}\#\{i\le n:x_i\in J\}\to\lambda_d(J)$ for every subinterval $J$ of $[0,1]^d$, where $\lambda_d$ is Lebesgue measure. Equivalently, $D_n^*(x_1,\dots,x_n)\to0$. It is customary to call it a *low-discrepancy sequence* if $D_n^*=O(n^{-1}(\log n)^d)$ as $n\to\infty$. In contrast, independent uniform points satisfy

$$\limsup_{n\to\infty}\frac{\sqrt{2n}\,D_n^*}{\sqrt{\log\log n}}=1 \quad\text{almost surely}$$

(Chung in dimension one, Kiefer in all dimensions).

## Depends on

Its statement uses only the notions recalled above.

## Sources

- H. Niederreiter, *Random Number Generation and Quasi-Monte Carlo Methods*, CBMS-NSF Regional Conference Series in Applied Mathematics 63, SIAM, Philadelphia, 1992:
    - §2.1, p. 14: uniform distribution (2.3), discrepancy (2.4), its range $[0,1]$, and Definition 2.1 (star discrepancy);
    - §2.1, p. 17: equivalence of uniform distribution and $D_n^*\to0$;
    - §3.1, p. 32: the low-discrepancy convention;
    - §7.2, pp. 166–167: the two-sided Kolmogorov test and the iterated-logarithm laws (7.1) and (7.4).
- J. Kiefer, On large deviations of the empiric d.f. of vector chance variables and a law of the iterated logarithm, *Pacific Journal of Mathematics* 11 (1961), 649–660, <https://msp.org/pjm/1961/11-2/pjm-v11-n2-p17-s.pdf>: Theorem 2, equation (1.6).
