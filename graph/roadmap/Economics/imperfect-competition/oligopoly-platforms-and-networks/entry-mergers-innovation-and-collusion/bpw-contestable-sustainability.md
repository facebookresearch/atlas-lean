# Baumol-Panzar-Willig contestable markets

In a perfectly contestable market, where entrants share incumbents' technology and face no sunk costs, every sustainable industry configuration gives each firm zero profit, and any product produced by two or more firms is priced at its marginal cost.

**Setting.** Products $k=1,\dots,\ell$; market demand $Q:\mathbb{R}^\ell_+\to\mathbb{R}^\ell_+$; a common cost function $C$ with $C(0)=0$, available to incumbents and entrants alike. A configuration is $m\ge 1$ output vectors $y^1,\dots,y^m\ge 0$ with a price vector $p$.

**Definition (Sustainable configuration).** The configuration is feasible if $\sum_jy^j=Q(p)$ and $p\cdot y^j-C(y^j)\ge 0$ for all $j$. It is sustainable if it is feasible and every entry plan $(p^e,y^e)$ with $p^e\le p$ and $y^e\le Q(p^e)$ satisfies

$$
p^e\cdot y^e-C(y^e)\le 0 .
$$

**Theorem (Baumol, Panzar and Willig 1982).** In any sustainable configuration:

- every firm earns zero profit;
- if product $k$ is produced in positive quantity by at least two firms and $C$ is differentiable at $y^j$ with $y^j_k>0$, then

    $$
    p_k=\frac{\partial C}{\partial y_k}(y^j).
    $$

## Depends on

None.

## Proof depends on

None.

## Proof

The entry plan $(p,y^j)$ is admissible because $y^j\le Q(p)$, so $p\cdot y^j-C(y^j)\le 0$; with feasibility this gives zero profit. If another firm also produces $k$, then $y^j_k<Q_k(p)$, so $(p,y^j\pm\delta e_k)$ is admissible for small $\delta>0$. Zero profit at $y^j$ then forces $\pm\delta\big(p_k-\partial C(y^j)/\partial y_k\big)+o(\delta)\le 0$, hence equality.

## Sources

- William J. Baumol, John C. Panzar and Robert D. Willig, Contestable Markets and the Theory of Industry Structure (Harcourt Brace Jovanovich, 1982). Review of the book: [Canadian Journal of Economics 15 (1982), 774](https://doi.org/10.2307/134928)
