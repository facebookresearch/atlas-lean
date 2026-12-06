# Bose–Einstein occupation of independent modes

For finitely many independent bosonic modes with energies $\varepsilon_k$ and $\mu < \min_k \varepsilon_k$, the grand-canonical partition function factorizes as $\prod_k (1 - e^{-\beta(\varepsilon_k - \mu)})^{-1}$ and each mode has mean occupation $(e^{\beta(\varepsilon_k - \mu)} - 1)^{-1}$.

Let $K$ be a nonempty finite set of single-particle modes with energies $\varepsilon : K \to \mathbb{R}$, and fix $\beta > 0$ and chemical potential $\mu \in \mathbb{R}$ strictly below the ground-mode energy:

$$
\mu < \min_{k \in K} \varepsilon_k.
$$

A bosonic occupation configuration is $n : K \to \mathbb{N}$ (unbounded nonnegative integer occupation per mode), with particle number $N(n) = \sum_{k \in K} n_k$ and energy $E(n) = \sum_{k \in K} n_k \varepsilon_k$. Put $q_k = e^{-\beta(\varepsilon_k - \mu)} \in (0, 1)$, $w(n) = e^{-\beta(E(n) - \mu N(n))} = \prod_{k \in K} q_k^{n_k}$, $\Xi = \sum_{n \in \mathbb{N}^K} w(n)$, and $\mathbb{P}(n) = w(n) / \Xi$. Define the Bose–Einstein occupation function on $(\mu, \infty)$ by

$$
n_B(\varepsilon) = \frac{1}{e^{\beta(\varepsilon - \mu)} - 1}.
$$

**Theorem.**

1. The series $\Xi$ converges absolutely and factorizes over modes:

$$
\Xi = \prod_{k \in K} \frac{1}{1 - e^{-\beta(\varepsilon_k - \mu)}}.
$$

2. Under $\mathbb{P}$, the mode occupations $(n_k)_{k \in K}$ are mutually independent geometric random variables with $\mathbb{P}(n_k = m) = (1 - q_k) q_k^m$ for all $m \in \mathbb{N}$.

3. The expected particle number, mean energy, and mode occupation variance satisfy

$$
\langle n_k \rangle = n_B(\varepsilon_k), \qquad \langle N \rangle = \sum_{k \in K} n_B(\varepsilon_k) = \frac{1}{\beta} \frac{\partial \log \Xi}{\partial \mu},
$$

$$
\langle E \rangle = \sum_{k \in K} \varepsilon_k\, n_B(\varepsilon_k), \qquad \operatorname{Var}(n_k) = n_B(\varepsilon_k)\big(1 + n_B(\varepsilon_k)\big).
$$

Unlike fermionic modes (where exclusion bounds $n_k \in \{0, 1\}$ and allows any $\mu \in \mathbb{R}$), the condition $\mu < \min_k \varepsilon_k$ is necessary and sufficient for convergence of $\Xi$, and $\operatorname{Var}(n_k) > \langle n_k \rangle$ exhibits bosonic bunching (super-Poissonian fluctuations).

## Depends on

- [Partition function of a finite system](../../../Chemistry/chemical-thermodynamics/canonical-ensemble-of-a-finite-system/partition-function.md): grand-canonical Boltzmann weights extending the finite-state partition function
- [Bose enhancement for symmetrized products](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/identical-particles/bose-enhancement-for-symmetrized-products.md): symmetric bosonic Fock-space occupation multiplicity

## Proof depends on

- [Bose enhancement for symmetrized products](../../../Physics/quantum-mechanics/postulates-of-finite-dimensional-quantum-mechani/quantum-dynamics-and-matter/identical-particles/bose-enhancement-for-symmetrized-products.md): bosonic symmetric-sector multiplicity justifying unrestricted $n_k \in \mathbb{N}$

## Background

- [Fermi–Dirac occupation of independent modes](../../../Physics/quantum-theory-and-statistics/fermi-statistics-and-beta-spectra/fermi-dirac-occupation-of-independent-modes.md): fermionic grand-canonical counterpart with $n_k \in \{0, 1\}$

## Sources

- K. Huang, *Statistical Mechanics*, 2nd ed., Wiley, 1987, Chapter 8, §§8.4–8.5, [ISBN 978-0-471-81518-1](https://www.wiley.com/en-us/Statistical+Mechanics%2C+2nd+Edition-p-9780471815181).
- R. K. Pathria and P. D. Beale, *Statistical Mechanics*, 3rd ed., Academic Press, 2011, Chapter 6, §6.2, [doi:10.1016/C2009-0-62310-2](https://doi.org/10.1016/C2009-0-62310-2).
- O. Bratteli and D. W. Robinson, *Operator Algebras and Quantum Statistical Mechanics 2*, 2nd ed., Springer, 1997, §5.2.5, [doi:10.1007/978-3-662-03444-6](https://doi.org/10.1007/978-3-662-03444-6).
