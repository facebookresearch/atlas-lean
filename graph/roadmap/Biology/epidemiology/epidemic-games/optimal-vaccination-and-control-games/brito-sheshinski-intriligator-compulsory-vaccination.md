# Brito–Sheshinski–Intriligator externalities and compulsory vaccination

When individuals differ in vaccination cost and the infection risk of the unvaccinated falls with coverage, an interior voluntary equilibrium coverage is strictly below the welfare-maximizing coverage, because each vaccinee ignores the marginal benefit $-L(1-p)\pi'(p)$ to others; a per-dose subsidy of that size implements the optimum.

Let vaccination costs have a continuous distribution function $G$ that is strictly increasing on $[0,\bar c]$, let the infection probability of an unvaccinated individual be a differentiable function $\pi(p)$ of coverage $p\in[0,1]$ with $\pi'(p)<0$, and let infection cost $L>0$. Individuals vaccinate if and only if their cost is below $L\pi(p)$, so an equilibrium coverage $p_{\mathrm{eq}}$ solves $G^{-1}(p)=L\pi(p)$; welfare when the cheapest fraction $p$ vaccinates is $W(p)=-\int_0^{G^{-1}(p)}c\,dG(c)-L(1-p)\pi(p)$.

**Theorem (Brito, Sheshinski and Intriligator, 1991).** Under the hypotheses above, $W'(p)=-G^{-1}(p)+L\pi(p)-L(1-p)\pi'(p)$, so at an interior equilibrium $p_{\mathrm{eq}}\in(0,1)$

$$
W'(p_{\mathrm{eq}})=-L\,(1-p_{\mathrm{eq}})\,\pi'(p_{\mathrm{eq}})>0 ,
$$

and if $W$ is strictly concave on $[0,1]$ its maximizer satisfies $p_{\mathrm{opt}}>p_{\mathrm{eq}}$; a per-dose subsidy $s=-L(1-p_{\mathrm{opt}})\pi'(p_{\mathrm{opt}})$ makes $p_{\mathrm{opt}}$ the equilibrium when $p_{\mathrm{opt}}<1$. Boundary cases can coincide (for example when everyone vaccinates under both criteria), and compulsory universal vaccination can yield lower welfare than voluntary vaccination when costs are sufficiently heterogeneous.

## Depends on

None.

## Proof depends on

- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/intermediate-value-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Steady-state infection risk as a function of coverage and individual vaccination decisions.
2. Equilibrium and welfare-maximizing coverages and the externality term.
3. Welfare comparison of voluntary, compulsory and subsidized regimes.

## Sources

- [D. L. Brito, E. Sheshinski and M. D. Intriligator, *Externalities and compulsary vaccinations*, Journal of Public Economics 45 (1991), 69-90](https://doi.org/10.1016/0047-2727(91)90048-7)
