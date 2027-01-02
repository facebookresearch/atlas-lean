# Lewbel generalized composite commodity theorem

Group demands can be treated as utility-derived demands in group price indexes even when relative prices within groups vary, provided those relative prices are independent of the indexes and income. They then act like unobserved preference heterogeneity, and no separability is needed.

**Setting.** Partition goods into groups $I=1,\dots,G$. Let $V(p,m)$ be the differentiable indirect utility of a continuous, locally nonsatiated utility, with Marshallian demand $x(p,m)$. Fix group price indexes $P_I>0$, write within-group relative prices $\rho_i=\ln(p_i/P_I)$ for $i\in I$, so $p_i=P_Ie^{\rho_i}$, and define composite demand $X_I=\sum_{i\in I}p_ix_i/P_I$.

**Theorem (Lewbel 1996).**

1. For each fixed $\rho$, $\tilde V(P,m;\rho)=V\big((P_Ie^{\rho_i})_{i},m\big)$ is a valid indirect utility in $(P,m)\in\mathbb{R}^G_{++}\times\mathbb{R}_{++}$, and by Roy's identity

    $$
    X_I=H_I(P,m;\rho)=-\frac{\partial\tilde V/\partial P_I}{\partial\tilde V/\partial m}=\sum_{i\in I}e^{\rho_i}x_i(p,m),
    $$

    whenever $\partial\tilde V/\partial m\neq 0$.
2. If the distribution of $\rho$ is independent of $(P,m)$, observed composite demands are $H(P,m;\rho)$ with $\rho$ an independent preference parameter, so the group system has all properties of utility-derived demand in $(P,m)$ with random preferences.

## Expansion

- Since $p$ is linear in $P$ for fixed $\rho$, $\tilde V$ inherits homogeneity of degree zero, monotonicity and quasiconvexity in prices.
- Differentiate $\tilde V$ in $P_I$ by the chain rule and apply Roy's identity to $V$ to obtain the composite formula.
- Independence of $\rho$ from $(P,m)$ lets $\rho$ play the role of an unobserved taste shift, which yields the stochastic integrability statement.

## Depends on

- [Weak and strong separability](weak-separability.md)
- [Indirect utility function](../../../consumer-theory/compensating-variation/indirect-utility.md)

## Proof depends on

- [Roy's identity](../../../consumer-theory/duality-of-expenditure-and-indirect-utility/roy-s-identity.md)
- [Hicks-Leontief composite commodity theorem](hicks-leontief-composite-commodity.md)

## Sources

- Lewbel (1996), Aggregation without separability: a generalized composite commodity theorem, American Economic Review 86(3), 524-543 (original paper).
- Related record (a 1998 working paper testing this theorem on meat demand): [doi:10.22004/ag.econ.20895](https://doi.org/10.22004/ag.econ.20895)
