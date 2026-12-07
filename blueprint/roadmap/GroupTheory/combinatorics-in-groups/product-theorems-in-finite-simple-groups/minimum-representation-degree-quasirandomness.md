# Minimal nontrivial representation degree and quasirandom groups

The *minimal nontrivial representation degree* $D(G)$ of a finite group $G$ ($|G| \ge 2$) is defined as the minimum dimension of a nontrivial finite-dimensional complex representation of $G$; $G$ is $D$-quasirandom when $D(G) \ge D$.

Let $G$ be a finite group of order $|G| \ge 2$. The *minimal nontrivial complex representation degree* $D(G)$ of $G$ is defined by

$$D(G) := \min\bigl\{\dim_{\mathbb{C}} V : (\rho, V) \text{ is a nontrivial finite-dimensional complex representation of } G\bigr\},$$

where a representation $\rho : G \to \mathrm{GL}(V)$ is nontrivial if $\rho(g) \ne \mathrm{id}_V$ for some $g \in G$ (equivalently, the minimum runs over all nontrivial irreducible complex representations of $G$). For a real threshold $D \ge 1$, the group $G$ is called *$D$-quasirandom* (in the sense of Gowers) if $D(G) \ge D$.

Every finite group with a nontrivial abelian quotient has $D(G) = 1$, whereas non-abelian finite simple groups have large $D(G)$ (for example, $D(\mathrm{PSL}_2(\mathbb{F}_p)) \ge (p - 1)/2$ for odd primes $p$ and $D(A_n) = n - 1$ for $n \ge 7$).

## Depends on

- [Character of a representation](../../../RepresentationTheory/finite-group-representations/characters-of-representations/representation-character.md)

## Proof depends on

None.

## Sources

- W. T. Gowers, *Quasirandom groups*, Combin. Probab. Comput. 17(3) (2008), 363–387, Section 3, [DOI: 10.1017/s0963548307008826](https://doi.org/10.1017/s0963548307008826).
