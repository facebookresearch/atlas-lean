# Carothers Degree-of-Polymerization and Gel-Point Equation

In step-growth polymerization without ring formation, the number-average degree of polymerization at extent of reaction $p$ is exactly $X_n = 2/(2 - p f_{\mathrm{av}})$, where $f_{\mathrm{av}}$ is the average monomer functionality; its divergence gives the Carothers gel-point estimate $p_c = 2/f_{\mathrm{av}}$.

Setting. Start with $N_0 \ge 1$ monomer molecules carrying a total of $G \ge 1$ functional groups, and set $f_{\mathrm{av}} = G/N_0$. Each reaction step joins two functional groups into one bond, and the structure at any stage is a graph whose vertices are the monomer units and whose edges are the bonds formed. Assume no intramolecular reaction occurs, so that every bond joins two previously distinct molecules and the graph is a forest. Let $p \in [0,1]$ be the fraction of all $G$ functional groups that have reacted, so the number of bonds is $B = pG/2$.

Theorem. The number of molecules is $N = N_0 - B = N_0(1 - p f_{\mathrm{av}}/2)$, and whenever $p f_{\mathrm{av}} < 2$ the number-average degree of polymerization is

$$
X_n = \frac{N_0}{N} = \frac{2}{2 - p\, f_{\mathrm{av}}} .
$$

For bifunctional monomers ($f_{\mathrm{av}} = 2$) this is $X_n = 1/(1-p)$ for $0 \le p < 1$. Since a forest on $N_0$ vertices has at least one component, the constraint $N \ge 1$ forces $p \le 2(N_0 - 1)/G$, and in the limit $N_0 \to \infty$ at fixed $f_{\mathrm{av}}$ the quantity $X_n$ diverges as $p$ increases to the Carothers gel-point estimate

$$
p_c^{\mathrm{Car}} = \frac{2}{f_{\mathrm{av}}} .
$$

For homopolymerization of $f$-functional monomers ($f_{\mathrm{av}} = f \ge 3$) this exceeds the Flory–Stockmayer statistical gel point $\alpha_c = 1/(f-1)$, since $1/(f-1) < 2/f$ is equivalent to $f > 2$; thus the Carothers value is a strict upper bound for the statistical gel point in that case.

## Context

The Carothers equation is the basic bookkeeping law of step-growth polymerization, explaining why high conversion is required for high molecular weight and giving a first estimate of the conversion at which a branched system forms an infinite network.

## Depends on

None.

## Proof depends on

None.

## Expansion

The core identity is the graph-theoretic fact that a forest with $N_0$ vertices and $B$ edges has exactly $N_0 - B$ connected components, proved by induction on $B$ since each edge between distinct components merges two of them. Counting reacted groups gives $2B = pG$, hence $N = N_0 - pG/2$ and the formula for $X_n$ after dividing by $N_0$. The gel-point estimate is the value where the limiting expression $2/(2 - pf_{\mathrm{av}})$ blows up, and the comparison with $1/(f-1)$ is an elementary inequality. Prerequisites are the component count for forests, a model of the reaction history as successive edge insertions between distinct components, and the definition of the Flory–Stockmayer threshold as the critical branching probability of the associated Galton–Watson tree.

## Sources

- W. H. Carothers, Polymers and polyfunctionality, Trans. Faraday Soc. 32 (1936) 39–49. [doi:10.1039/tf9363200039](https://doi.org/10.1039/tf9363200039)
