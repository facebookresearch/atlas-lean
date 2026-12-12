# Existence of regular Bohr sets

For every nonempty frequency set $\Gamma \subseteq \widehat{G}$ of rank $d$ and every $\rho_0 \in (0, 1/2]$, there exists $\rho \in [\rho_0/2, \rho_0]$ for which the Bohr set $B(\Gamma, \rho)$ has small boundary under small radius perturbations.

Let $(G, +)$ be a finite abelian group and let $\Gamma \subseteq \widehat{G}$ be nonempty of rank $d = |\Gamma| \ge 1$. A Bohr set $B(\Gamma, \rho)$ ($\rho > 0$) is called regular if for every real $\kappa$ with $|\kappa| \le \frac{1}{100 d}$,

$$(1 - 100 d |\kappa|) |B(\Gamma, \rho)| \le |B(\Gamma, (1 + \kappa)\rho)| \le (1 + 100 d |\kappa|) |B(\Gamma, \rho)|.$$

**Theorem (Bourgain):** For every $\rho_0 \in (0, 1/2]$, there exists $\rho \in [\rho_0/2, \rho_0]$ such that $B(\Gamma, \rho)$ is regular.

The proof defines the nondecreasing function $f(u) = \log_2 |B(\Gamma, 2^u \rho_0)|$ for $u \in [-1, 0]$. By the radius-doubling bound, $f(0) - f(-1) \le 2d$. Applying a Vitali covering argument to the set of points $u \in [-1, 0]$ where some small perturbation violates the Lipschitz slope bound shows that this bad set has Lebesgue measure strictly less than $1$, so a regular radius exists.

## Depends on

- [Bohr set in a finite abelian group](bohr-set-finite-abelian-group.md)

## Proof depends on

- [Bohr set in a finite abelian group](bohr-set-finite-abelian-group.md)
- [Volume lower bound and doubling inequality for Bohr sets](bohr-set-volume-and-doubling-bounds.md)

## Sources

- J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal. 9(5) (1999), 968–984, Lemma 1, [DOI: 10.1007/s000390050105](https://doi.org/10.1007/s000390050105).
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press (2006), §4.4, [DOI: 10.1017/cbo9780511755149](https://doi.org/10.1017/cbo9780511755149).
