# Localized density increment on regular Bohr sets for 3-APs

A dense subset $A$ of a regular Bohr set $B$ in $\mathbb{Z}/N\mathbb{Z}$ with no nontrivial three-term arithmetic progressions exhibits Fourier bias that produces a $c \alpha^2$ density increment on a sub-Bohr set of rank at most $d + 1$.

There exist absolute constants $c_0, c_1, C_0 > 0$ such that the following holds. Let $N \ge 3$ be an odd integer, let $G = \mathbb{Z}/N\mathbb{Z}$, let $B = B(\Gamma, \rho)$ be a regular Bohr set of rank $d = |\Gamma| \ge 1$ and radius $\rho \in (0, 1/2]$, and let $A \subseteq B$ have relative density $\alpha = |A|/|B| > 0$.

Assume that $A$ contains no nontrivial three-term arithmetic progression $x, x + y, x + 2y$ ($y \neq 0$) and that the group size satisfies

$$N \ge \alpha^{-2} \left( \frac{C_0 d}{\alpha \rho} \right)^d.$$

Then there exist a character $\xi \in \widehat{G}$, a shift $x \in G$, and a regular Bohr set $B'' = B(\Gamma \cup \{\xi\}, \rho'')$ of rank at most $d + 1$ and radius $\rho'' \ge c_1 \alpha^2 \rho / d^2$ such that

$$|(A - x) \cap B''| \ge (\alpha + c_0 \alpha^2) |B''|.$$

The lower bound on $N$ guarantees that the companion regular Bohr set $B' = B(\Gamma, \rho')$ (with $\rho' \in [c' \alpha \rho / d, 2 c' \alpha \rho / d]$) has size $|B'| > 2 \alpha^{-2}$, forcing the trivial $y = 0$ contribution $|A|$ to be smaller than $\frac{1}{2} \alpha^3 |B| |B'|$. Localizing on regular Bohr sets increases the rank by only $1$ per step while shrinking the radius polynomially in $\alpha / d$, improving Roth's $N / \log\log N$ upper bound to Bourgain's $N (\log\log N / \log N)^{1/2}$.

## Depends on

- [Bohr set in a finite abelian group](bohr-set-finite-abelian-group.md)
- [Existence of regular Bohr sets](regular-bohr-set-existence.md)

## Proof depends on

- [Bohr set in a finite abelian group](bohr-set-finite-abelian-group.md)
- [Volume lower bound and doubling inequality for Bohr sets](bohr-set-volume-and-doubling-bounds.md)
- [Existence of regular Bohr sets](regular-bohr-set-existence.md)
- [Plancherel formula on a finite abelian group](../../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-transform-on-finite-abelian-groups/dft-plancherel.md)

## Sources

- J. Bourgain, *On triples in arithmetic progression*, Geom. Funct. Anal. 9(5) (1999), 968–984, §2–3, [DOI: 10.1007/s000390050105](https://doi.org/10.1007/s000390050105).
- T. Tao and V. H. Vu, *Additive Combinatorics*, Cambridge University Press (2006), §10.2, [DOI: 10.1017/cbo9780511755149](https://doi.org/10.1017/cbo9780511755149).
