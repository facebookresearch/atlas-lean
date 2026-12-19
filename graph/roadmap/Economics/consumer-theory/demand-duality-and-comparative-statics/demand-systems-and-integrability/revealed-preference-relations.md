# Revealed preference relations and GARP

Revealed preference relations turn finitely many observed price-quantity choices into comparisons between bundles. WARP and SARP as defined here are necessary for a unique-maximizer rationalization. GARP is necessary for rationalization by a locally nonsatiated preference even when maximizers are not unique.

**Setting.** Fix $n\ge1$ goods and a finite data set of observations $(p^t,x^t)$, $t=1,\dots,T$, with prices $p^t\in\mathbb{R}^n_{++}$ and chosen bundles $x^t\in\mathbb{R}^n_+$.

**Definition (revealed preference relations).**

- $x^t$ is *directly revealed preferred* to a bundle $x\in\mathbb{R}^n_+$, written $x^t\,R^0\,x$, if $p^t\cdot x\le p^t\cdot x^t$.
- $x^t$ is *strictly directly revealed preferred* to $x$, written $x^t\,P^0\,x$, if $p^t\cdot x<p^t\cdot x^t$.
- $x^s$ is *revealed preferred* to $x^t$, written $x^s\,R\,x^t$, if there is a chain $s=t_0,t_1,\dots,t_k=t$ of observations with $x^{t_{i-1}}\,R^0\,x^{t_i}$ for $i=1,\dots,k$; that is, $R$ is the transitive closure of $R^0$ on observed bundles.

**Definition (axioms).**

- WARP: for all $s,t$ with $x^s\ne x^t$, $x^s\,R^0\,x^t$ implies that $x^t\,R^0\,x^s$ fails.
- SARP: for all $s,t$ with $x^s\ne x^t$, $x^s\,R\,x^t$ implies that $x^t\,R^0\,x^s$ fails.
- GARP: for all $s,t$, $x^s\,R\,x^t$ implies that $x^t\,P^0\,x^s$ fails, that is,

$$
x^s\,R\,x^t\ \Longrightarrow\ p^t\cdot x^t\le p^t\cdot x^s .
$$

SARP implies both WARP and GARP. For a demand function $x(p,m)$ the same relations are applied to all pairs of observations $(p,x(p,m))$ with $p\in\mathbb{R}^n_{++}$ and $m>0$, which defines the weak and strong axioms for demand functions.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Houthakker (1950), Revealed preference and the utility function, Economica 17](https://doi.org/10.2307/2549382)
- [Ville (1951), The existence-conditions of a total utility function, Review of Economic Studies 19](https://doi.org/10.2307/2295741)
- [Varian (1982), The nonparametric approach to demand analysis, Econometrica 50](https://doi.org/10.2307/1912771)
