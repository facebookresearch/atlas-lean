# Latin hypercube sample

For integers $d, n \ge 1$, a *Latin hypercube sample* of $n$ points in $[0,1)^d$ is the random family $X_1, \dots, X_n$, $X_i = (X_{i1}, \dots, X_{id})$, given by

$$X_{ij} = \frac{\pi_j(i - 1) + U_{ij}}{n}, \qquad 1 \le i \le n,\ 1 \le j \le d,$$

where $\pi_1, \dots, \pi_d$ are [uniformly random permutations](../average-case-running-time/uniform-permutation.md) of $\{0, 1, \dots, n-1\}$, the $U_{ij}$ are uniform on $[0, 1)$, and all the $\pi_j$ and $U_{ij}$ are independent. Each coordinate is *stratified*: since $\pi_j$ is a bijection and $0 \le U_{ij} < 1$, for every $j$ and every $a \in \{0, \dots, n-1\}$ exactly one of the points, the one with $\pi_j(i - 1) = a$, has $X_{ij} \in [a/n, (a+1)/n)$. For a function $f$ on $[0,1)^d$, the *Latin hypercube estimate* of $\mu = \int_{[0,1]^d} f(x)\,dx$ is

$$\hat\mu_{\mathrm{LHS}} = \frac1n \sum_{i=1}^n f(X_i).$$

## Depends on

- [Uniformly random rearrangement of a list](../average-case-running-time/uniform-permutation.md)

## Sources

- M. Stein, Large sample properties of simulations using Latin hypercube sampling, *Technometrics* 29 (1987), 143–151, <https://www.stat.cmu.edu/technometrics/80-89/VOL-29-02/v2902143.pdf>: §1, the estimate (1) (p. 143); §2, the construction (2) for independent components, here uniform, with $p_{ik} = \pi_k(i - 1) + 1$ and $\xi_{ik} = U_{ik}$, and the stratification of each margin (p. 144).
- M. D. McKay, R. J. Beckman and W. J. Conover, A comparison of three methods for selecting values of input variables in the analysis of output from a computer code, *Technometrics* 21 (1979), 239–245, <https://www.stat.cmu.edu/technometrics/70-79/VOL-21-02/v2102239.pdf>: §2 and Appendix §8.3 (p. 244), the cells of probability $n^{-d}$, the condition that for each coordinate the interval numbers of the selected cells form a permutation, and one observation in each selected cell.
