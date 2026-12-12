# Characterization of the linear expenditure system

A complete demand system whose expenditures are linear in prices and income satisfies adding-up and Slutsky symmetry only if it is the linear expenditure system, provided at least two marginal budget shares are nonzero.

**Setting.** Fix $n\ge2$ and real constants $c_i$, $b_{ij}$. Consider the demand system on $\mathbb{R}^n_{++}\times(0,\infty)$ given by

$$
p_i\,x_i(p,m)=c_i\,m+\sum_{j=1}^{n}b_{ij}\,p_j,\qquad i=1,\dots,n .
$$

It is automatically homogeneous of degree zero. Adding-up means $\sum_ip_ix_i(p,m)=m$ for all $(p,m)$, that is $\sum_ic_i=1$ and $\sum_ib_{ij}=0$ for every $j$.

**Theorem (Samuelson 1947; Stone 1954).** Suppose adding-up holds, the Slutsky matrix is symmetric everywhere, and at least two of the $c_i$ are nonzero. Then there is $\gamma\in\mathbb{R}^n$ such that, with $\beta_i=c_i$,

$$
p_i\,x_i(p,m)=p_i\gamma_i+\beta_i\Bigl(m-\sum_{j=1}^{n}p_j\gamma_j\Bigr),\qquad\sum_{i=1}^{n}\beta_i=1 .
$$

The hypothesis on the $c_i$ cannot be dropped: for $n=2$, $p_1x_1=m+ap_1-dp_2$ and $p_2x_2=dp_2-ap_1$ with $a\ne0$ satisfy adding-up and symmetry but are not of this form. If $\beta_i>0$ for all $i$, the system is generated on $\{m>p\cdot\gamma\}$ by the utility $\sum_i\beta_i\log(x_i-\gamma_i)$ on $\{x>\gamma\}$.

## Depends on

- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Proof depends on

None.

## Sources

- [Samuelson (1947), Some implications of linearity, Review of Economic Studies 15](https://doi.org/10.2307/2295997)
- Stone (1954), Linear expenditure systems and demand analysis, Economic Journal 64.
