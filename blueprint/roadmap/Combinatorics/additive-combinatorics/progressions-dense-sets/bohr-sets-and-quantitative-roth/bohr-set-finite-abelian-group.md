# Bohr set in a finite abelian group

A Bohr set $B(\Gamma, \rho)$ in a finite abelian group $G$ consists of all elements whose evaluations under a finite frequency set $\Gamma \subseteq \widehat{G}$ lie within $\rho$ of $0$ modulo $1$.

Let $(G, +)$ be a finite abelian group and let $\widehat{G} = \mathrm{Hom}(G, \mathbb{R}/\mathbb{Z})$ denote its dual group of additive characters written modulo $1$. For $t \in \mathbb{R}/\mathbb{Z}$, let $\|t\|_{\mathbb{R}/\mathbb{Z}} \in [0, 1/2]$ denote the distance from $t$ to $\mathbb{Z}$.

Given a finite subset $\Gamma \subseteq \widehat{G}$ (the frequency set) and any real radius $\rho > 0$, the Bohr set of rank $d = |\Gamma|$ and radius $\rho$ is

$$B(\Gamma, \rho) = \left\{ x \in G : \|\gamma(x)\|_{\mathbb{R}/\mathbb{Z}} \le \rho \text{ for all } \gamma \in \Gamma \right\}.$$

For $\rho \ge 1/2$ one has $B(\Gamma, \rho) = G$. Every Bohr set contains $0$, is symmetric ($-B(\Gamma, \rho) = B(\Gamma, \rho)$), and acts as an approximate subgroup under radius addition:

$$B(\Gamma, \rho_1) + B(\Gamma, \rho_2) \subseteq B(\Gamma, \rho_1 + \rho_2)$$

for all $\rho_1, \rho_2 > 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal. 9(5) (1999), 968–984, §2, [DOI: 10.1007/s000390050105](https://doi.org/10.1007/s000390050105).
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press (2006), §4.4, [DOI: 10.1017/cbo9780511755149](https://doi.org/10.1017/cbo9780511755149).
