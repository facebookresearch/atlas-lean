# Volume lower bound and doubling inequality for Bohr sets

A Bohr set $B(\Gamma, \rho)$ of rank $d$ and radius $\rho \in (0, 1/2]$ in a finite abelian group $G$ has size at least $(\rho/2)^d |G|$ and satisfies the radius-doubling bound $|B(\Gamma, 2\rho)| \le 4^d |B(\Gamma, \rho)|$.

Let $(G, +)$ be a finite abelian group, let $\Gamma \subseteq \widehat{G}$ be a frequency set of rank $d = |\Gamma|$, and let $\rho \in (0, 1/2]$.

1. **Volume lower bound:**

$$|B(\Gamma, \rho)| \ge \left(\frac{\rho}{2}\right)^d |G|.$$

2. **Radius-doubling bound:**

$$|B(\Gamma, 2\rho)| \le 4^d |B(\Gamma, \rho)|.$$

For (1), partition the torus $(\mathbb{R}/\mathbb{Z})^d$ into $\lceil 1/\rho \rceil^d$ axis-parallel cubes of side length $1/\lceil 1/\rho \rceil \le \rho$; by the pigeonhole principle, some cube receives at least $|G| / \lceil 1/\rho \rceil^d$ images under $x \mapsto (\gamma(x))_{\gamma \in \Gamma}$, and differences of elements in that cube lie in $B(\Gamma, \rho)$ (with $\lceil 1/\rho \rceil \le 2/\rho$ since $\rho \le 1/2$). For (2), cover $[-2\rho, 2\rho]^d$ (modulo $\mathbb{Z}^d$) by at most $4^d$ cubes of side $\rho$; picking one representative per nonempty cube covers $B(\Gamma, 2\rho)$ by at most $4^d$ translates of $B(\Gamma, \rho)$.

## Depends on

- [Bohr set in a finite abelian group](bohr-set-finite-abelian-group.md)

## Proof depends on

- [Bohr set in a finite abelian group](bohr-set-finite-abelian-group.md)

## Sources

- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press (2006), §4.4, [DOI: 10.1017/cbo9780511755149](https://doi.org/10.1017/cbo9780511755149).
- J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal. 9(5) (1999), 968–984, §2, [DOI: 10.1007/s000390050105](https://doi.org/10.1007/s000390050105).
