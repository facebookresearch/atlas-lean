# Fermi–Dirac occupation of independent modes

In the grand-canonical ensemble of fermions on finitely many one-particle modes, with each mode empty or singly occupied, the partition function factorizes over modes and the occupations are independent, each equal to one with probability $1/(e^{\beta(\varepsilon - \mu)} + 1)$.

**Theorem.** Let $K$ be a finite set of one-particle modes with energies $\varepsilon : K \to \mathbb R$, let $\beta > 0$ and $\mu \in \mathbb R$. A configuration is $n \in \{0, 1\}^K$, with particle number $N(n) = \sum_k n_k$ and energy $\mathcal E(n) = \sum_k n_k \varepsilon_k$. Put $w(n) = e^{-\beta(\mathcal E(n) - \mu N(n))}$, $\Xi = \sum_n w(n)$ and $\mathbb P(n) = w(n)/\Xi$, and let

$$
f(\varepsilon) = \frac{1}{e^{\beta(\varepsilon - \mu)} + 1} .
$$

1. $\Xi = \prod_{k \in K} \big(1 + e^{-\beta(\varepsilon_k - \mu)}\big)$.
2. Under $\mathbb P$ the occupations $n_k$ are independent, and $\mathbb P(n_k = 1) = f(\varepsilon_k)$.
3. $\langle N \rangle = \sum_k f(\varepsilon_k) = \beta^{-1}\, \partial_\mu \log \Xi$, $\langle \mathcal E \rangle = \sum_k \varepsilon_k f(\varepsilon_k)$, and $\operatorname{Var}(n_k) = f(\varepsilon_k)(1 - f(\varepsilon_k)) = -\beta^{-1} f'(\varepsilon_k)$.
4. $0 < f < 1$, $f(\mu) = \tfrac12$, $f$ is strictly decreasing, and as $\beta \to \infty$ with $\mu$ fixed, $f(\varepsilon) \to 1$ for $\varepsilon < \mu$ and $f(\varepsilon) \to 0$ for $\varepsilon > \mu$.

At most one particle per mode is the exclusion principle; the law is named after Fermi and Dirac (attribution only). Part 4 is the zero-temperature filled Fermi sea up to $\mu$. With $K$ finite the model is exact; the ideal gas in a box is its limit over growing sets of modes. Whether a real gas behaves this way is an empirical question the theorem does not address.

## Depends on

None.

## Proof depends on

None.

## Expansion

Since $w(n) = \prod_k x_k^{n_k}$ with $x_k = e^{-\beta(\varepsilon_k - \mu)} > 0$, summing over $\{0,1\}^K$ gives part 1; this is [`Finset.prod_one_add`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Ring/Finset.lean) in Mathlib at the linked revision, applied to the subsets $\{k : n_k = 1\}$. The same factorization makes $\mathbb P$ a product of Bernoulli laws with parameter $x_k/(1 + x_k) = f(\varepsilon_k)$, which gives parts 2 and 3; $f' = -\beta f(1 - f)$ is a one-line derivative. Part 4 is elementary. The ensemble is a finite canonical ensemble for the energy $\mathcal E - \mu N$, so the normalization and positivity lemmas of Physlib's `CanonicalEnsemble` in [`Physlib/StatisticalMechanics/CanonicalEnsemble/Finite.lean`](https://github.com/leanprover-community/physlib/blob/7d983883c51c3b2519026b9fff4a1d9d6bc44ad2/Physlib/StatisticalMechanics/CanonicalEnsemble/Finite.lean) apply to it.

## Sources

Support (read for this page):

- "Fermi–Dirac statistics", *Wikipedia*, revision 1383119416, section "Grand canonical ensemble" ([permanent link](https://en.wikipedia.org/w/index.php?title=Fermi%E2%80%93Dirac_statistics&oldid=1383119416)): each level a separate grand canonical ensemble with partition function $1 + e^{(\mu - \varepsilon)/k_BT}$, the mean occupation, and the variance $\bar n(1 - \bar n)$.

Attribution (originals were not consulted; cited for attribution only):

- E. Fermi, "Zur Quantelung des idealen einatomigen Gases", *Zeitschrift für Physik* 36 (1926), 902–912, [doi:10.1007/BF01400221](https://doi.org/10.1007/BF01400221)
- P. A. M. Dirac, "On the theory of quantum mechanics", *Proceedings of the Royal Society of London A* 112 (1926), 661–677, [doi:10.1098/rspa.1926.0133](https://doi.org/10.1098/rspa.1926.0133)

Scope: the product over finitely many modes and the independence of occupations restate the support's level-by-level ensemble; the zero-temperature limit is elementary.
