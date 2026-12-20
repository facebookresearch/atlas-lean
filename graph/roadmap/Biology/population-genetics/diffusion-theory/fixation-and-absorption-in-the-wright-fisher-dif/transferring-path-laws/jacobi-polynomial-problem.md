# The Jacobi martingale problem on polynomials

Let $a,\kappa\ge 0$ and $\theta\in[0,1]$. On real polynomials restricted to $[0,1]$ set

$$
(Gp)(z)=\tfrac12 a z(1-z)p''(z)+\kappa(\theta-z)p'(z).
$$

This operator preserves the space of polynomials of degree at most $n$ for every
nonnegative integer $n$. For each Borel probability measure $\rho$ on $[0,1]$, there
exists a càdlàg $[0,1]$-valued process $Z$ with initial law $\rho$ for which

$$
p(Z_t)-\int_0^t (Gp)(Z_s)\,ds,\qquad t\ge 0,
$$

is a martingale in the natural filtration of $Z$ for every such polynomial $p$.
All these solutions for a given $\rho$ have the same law.

## Depends on

- [Martingale problems](../../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Proof depends on

- [Conditional polynomial-semigroup identity for martingale-problem solutions with triangular generators](../../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/conditional-polynomial-semigroup-identity-for-ma.md)
- [Semigroup-free uniqueness: conditional polynomial identities determine finite-dimensional laws](../../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/semigroup-free-uniqueness-conditional-polynomial.md)
- [Moment determinacy on compact subsets of Euclidean space](../../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/moment-determinacy-on-compact-subsets-of-r-d-sim.md)

## Expansion

The existence part needs the compact-state martingale existence theorem under the positive
maximum principle. The uniqueness part concerns polynomial tests and càdlàg paths, not a
hypothesis of continuous paths or a prescribed transition semigroup.

## Sources

- C. Cuchiero, M. Larsson and S. Svaluto-Ferro, *Polynomial jump-diffusions on the unit simplex*, Ann. Appl. Probab. 28 (2018), 2451–2500. Locators in [arXiv:1612.04266v2](https://arxiv.org/abs/1612.04266v2): §1.1 and Definition 2.1, p. 5; (2.1) and Theorem 2.3, pp. 6–7; §4, (4.1) and Type 0, pp. 12–13.
