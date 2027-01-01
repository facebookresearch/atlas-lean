# Brunnermeier-Pedersen margin and loss spirals

When speculators provide liquidity subject to a margin constraint, losses on existing positions and margins that rise as prices fall amplify the price impact of funding shocks; when the amplification is strong, equilibria multiply and prices can jump.

**Setting.** In the constrained regime of the Brunnermeier-Pedersen model, speculators' capital at price $p$ is $W(p)=\eta+x_0p$, with funding level $\eta\in\mathbb{R}$ and legacy long position $x_0\ge0$, and the margin per unit is $m(p)>0$, continuously differentiable. With a binding funding constraint, speculators hold $x(p)=W(p)/m(p)$. Customers supply $s(p)$ units, continuously differentiable with $s'(p)>0$. An equilibrium is a zero of the excess demand $E(p;\eta)=W(p)/m(p)-s(p)$ with $x(p)\ge0$.

**Theorem (Brunnermeier and Pedersen 2009).** At an equilibrium $p^\ast$ with holding $x^\ast=s(p^\ast)>0$ and

$$
\Delta=s'(p^\ast)-\frac{x_0}{m(p^\ast)}+\frac{x^\ast m'(p^\ast)}{m(p^\ast)}\ne0,
$$

the equilibrium price is locally a differentiable function of $\eta$ with

$$
\frac{\mathrm{d}p^\ast}{\mathrm{d}\eta}=\frac{1}{m(p^\ast)\,\Delta}.
$$

If $\Delta>0$, $x_0\ge0$ and $m'(p^\ast)\le0$ (destabilizing margins), then $\mathrm{d}p^\ast/\mathrm{d}\eta\ge1/(m(p^\ast)s'(p^\ast))$: the loss spiral ($x_0>0$) and the margin spiral ($m'<0$) each amplify the response. As $m(p^\ast)\,\Delta\downarrow0$ the sensitivity diverges; if the equilibrium funding curve $\eta(p)=m(p)s(p)-x_0p$ has a nondegenerate local extremum at an interior feasible price, nearby funding levels on one side have two local equilibria and those on the other side have none near that price. A jump of the highest equilibrium additionally requires global conditions on the remaining branches.

## Expansion

- Differentiate $E(p^\ast(\eta);\eta)=0$ by the implicit function theorem, using $\Delta\ne0$.
- Compare with the benchmark $x_0=0$, $m'=0$ to isolate the loss and margin terms.
- Relate a sign change of $\Delta$ to a fold of the equilibrium correspondence, which produces local multiplicity. The selected equilibrium jumps there only under further global assumptions on the other branches and the selection.

## Depends on

None.

## Proof depends on

None.

## Sources

- [M. K. Brunnermeier and L. H. Pedersen, Market liquidity and funding liquidity, Review of Financial Studies 22 (2009), 2201-2238](https://doi.org/10.1093/rfs/hhn098)
