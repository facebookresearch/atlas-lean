# Huxley's zero-density estimate for the Riemann zeta function

Huxley's zero-density theorem bounds $N(\sigma, T) \ll T^{(12/5)(1 - \sigma)} (\log T)^{44}$ uniformly for $\tfrac{1}{2} \le \sigma \le 1$ and $T \ge 2$, improving Ingham's exponent above $\sigma = \tfrac{3}{4}$.

There exists an absolute constant $C > 0$ such that for every real $\sigma$ with $\tfrac{1}{2} \le \sigma \le 1$ and every real $T \ge 2$,

$$
N(\sigma, T) \le C\, T^{\frac{12}{5}(1 - \sigma)} (\log T)^{44}.
$$

More precisely, for $\tfrac{3}{4} < \sigma \le 1$ Huxley's large-values method yields $N(\sigma, T) \ll T^{\frac{3(1 - \sigma)}{3\sigma - 1}} (\log T)^{44}$ (where $3\sigma - 1 > \tfrac{5}{4} > 0$), which together with Ingham's bound $N(\sigma, T) \ll T^{\frac{3(1 - \sigma)}{2 - \sigma}} (\log T)^5$ on $[\tfrac{1}{2}, \tfrac{3}{4}]$ establishes the uniform linear exponent $A = \tfrac{12}{5}$ across $[\tfrac{1}{2}, 1]$.

## Depends on

- [Zero-density counting function $N(\sigma, T)$](zero-density-counting-function.md)

## Proof depends on

- [Zero-density counting function $N(\sigma, T)$](zero-density-counting-function.md)
- [Ingham's zero-density estimate for the Riemann zeta function](ingham-zero-density-estimate.md)
- [The Montgomery–Vaughan weighted large sieve](../../../../distribution-of-primes/sieve-methods/large-sieve/weighted-large-sieve.md)

## Expansion

Break the proof into: (1) classifying nontrivial zeros $\rho = \beta + i\gamma$ with $\beta \ge \sigma$ into Type I (large Dirichlet polynomial of length $N$) and Type II (large Mellin integral on the critical line) zeros using a smooth zero-detecting polynomial; (2) proving Huxley's subdivision-of-intervals large-values estimate for well-spaced points of a Dirichlet polynomial $\sum_{N < n \le 2N} a_n n^{-s}$ via the Halász–Montgomery duality inequality and the mean-value theorem for Dirichlet polynomials; (3) deducing $N(\sigma, T) \ll T^{3(1 - \sigma)/(3\sigma - 1)} (\log T)^C$ for $\sigma > \tfrac{3}{4}$; and (4) combining with Ingham's bound on $[\tfrac{1}{2}, \tfrac{3}{4}]$ to obtain $N(\sigma, T) \ll T^{(12/5)(1 - \sigma)} (\log T)^{44}$ uniformly on $[\tfrac{1}{2}, 1]$.

## Sources

- M. N. Huxley, *On the difference between consecutive primes*, [Invent. Math. 15 (1972), 164–170](https://doi.org/10.1007/BF01418933).
- A. Ivić, [*The Riemann Zeta-Function: Theory and Applications*](https://store.doverpublications.com/products/9780486428130), Wiley (1985; Dover reprint 2003), Chapter 11, Theorem 11.1, p. 276.
