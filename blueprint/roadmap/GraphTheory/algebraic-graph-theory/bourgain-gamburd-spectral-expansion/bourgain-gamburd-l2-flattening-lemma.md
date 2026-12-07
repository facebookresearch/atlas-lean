# Bourgain–Gamburd $\ell^2$-flattening lemma in $\mathrm{SL}_2(\mathbb{F}_p)$

Any symmetric probability measure $\mu$ on $\mathrm{SL}_2(\mathbb{F}_p)$ that is far from uniform and avoids concentrating on cosets of proper subgroups decreases in $\ell^2$ norm by a factor $p^{-\varepsilon}$ under self-convolution.

For every real $\delta \in (0, 1/2)$ there exist constants $\varepsilon = \varepsilon(\delta) > 0$ and $p_0(\delta)$ such that for every prime $p \ge p_0(\delta)$ and every symmetric probability measure $\mu$ on $G = \mathrm{SL}_2(\mathbb{F}_p)$ satisfying:

1. **Far from uniform:** $\|\mu\|_2 \ge |G|^{-1/2 + \delta}$;
2. **Non-concentration on proper-subgroup cosets:** $\mu(g H) \le p^{-\delta}$ for every proper subgroup $H < G$ and every $g \in G$;

the self-convolution $\mu * \mu$ satisfies the $\ell^2$-flattening inequality

$$\|\mu * \mu\|_2 \le p^{-\varepsilon} \|\mu\|_2.$$

The proof argues by contradiction: if $\|\mu * \mu\|_2 > p^{-\varepsilon} \|\mu\|_2$, dyadic level-set decomposition and the non-commutative Balog–Szemerédi–Gowers theorem extract a $p^{O(\varepsilon)}$-approximate subgroup $H \subseteq G$ of size $|H| \approx \|\mu\|_2^{-2} \le |G|^{1 - 2\delta}$ with small tripling $|H \cdot H \cdot H| \le p^{O(\varepsilon)} |H|$; Helfgott's product theorem forces $H$ to lie inside a proper subgroup $H_0 < G$, contradicting hypothesis (2) after covering a large piece of $\mu$'s mass by a few cosets of $H$.

## Depends on

None.

## Proof depends on

- [Helfgott's product theorem in $\mathrm{SL}_2(\mathbb{F}_p)$](helfgott-sl2-product-theorem.md)
- [Non-commutative Balog–Szemerédi–Gowers theorem](non-commutative-balog-szemeredi-gowers.md)

## Sources

- J. Bourgain and A. Gamburd, *Uniform expansion bounds for Cayley graphs of $\mathrm{SL}_2(\mathbb{F}_p)$*, Ann. of Math. 167(2) (2008), 625–642, Proposition 2, [DOI: 10.4007/annals.2008.167.625](https://doi.org/10.4007/annals.2008.167.625).
