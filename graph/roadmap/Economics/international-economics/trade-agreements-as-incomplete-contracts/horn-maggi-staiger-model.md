# Horn–Maggi–Staiger model of trade agreements with contracting costs

Two countries, Home and Foreign, trade a freely traded numeraire and two goods. By mirror-image symmetry it suffices to consider good 1, which Home imports almost surely under free trade ($\tau=s=0$). Wages equal $1$. Home's representative citizen has utility $c_0 + u(c;\alpha) - \gamma \bar c + \sigma \bar X$ in this sector, where $c_0$ is numeraire consumption and $\bar c$ and $\bar X$ are aggregate consumption and production. The consumption and production externalities, measured by $\gamma$ and $\sigma$, are ignored by individuals and do not cross borders.

At each positive producer price $q$, Home's supply $X(q)$ and profit $\Pi(q)$ are the output $f(L)$ and profit $q f(L)-L$ at a profit-maximizing labor input $L\ge 0$. The technology $f$ is concave on nonnegative inputs, and supply and profit are nondecreasing at positive prices. For each real demand shifter $\alpha$, demand $d(p;\alpha)$ maximizes $u(c;\alpha)-pc$ over real consumption $c$ at every positive consumer price $p$. Consumer surplus is $\Gamma(p)=u(d(p;\alpha);\alpha)-p d(p;\alpha)$ at any price. Utility is concave in $c$ and demand is nonincreasing in $p$ on positive prices. Foreign has the same conditions on its own technology, supply $X^*$, profit $\Pi^*$, utility, demand $d^*$ and surplus $\Gamma^*$, with no shifter.

The state $(\sigma,\gamma,\alpha)$ has an arbitrary probability distribution on $\mathbb R^3$ subject to $\sigma>0$, $\gamma>0$ and $m(0,0)>0$ almost surely. Here $\alpha$ shifts Home's demand through its utility $u(c;\alpha)$, without a monotonicity requirement in $\alpha$. The model also specifies two real costs, $c_s$ per state variable and $c_p$ per policy variable.

- **Policies.** Home sets a specific import tariff $\tau$ and a specific production subsidy $s$; Foreign is passive in this sector. Prices satisfy $p = p^* + \tau$ and $q = p^* + \tau + s$, Foreign producer and consumer prices coincide, and for each $\alpha$ and every real policy pair the world price $p^*(\tau, s)$ clears the market: Home imports $m = d(p;\alpha) - X(q)$ equal Foreign exports $E^* = X^*(p^*) - d^*(p^*)$. A policy pair is nonprohibitive if $m>0$; Home is a natural importer if $m(0,0)>0$.
- **Payoffs.** $W(\tau, s) = \Gamma + \Pi + \tau m - sX + \sigma X - \gamma d$ for Home and $W^*(\tau, s) = \Gamma^* + \Pi^*$ for Foreign, all evaluated at the equilibrium prices; global welfare is $W^g = W + W^*$. For every $\sigma,\gamma>0$ and every real $\alpha$, both $W$ and $W^g$ are concave on the entire policy plane.

## Agreements and policy choices

Agreements and choices are defined separately for a given model. The model does not assume that a maximizing policy pair exists.

- **Noncooperation.** A proposed pair is a *noncooperative equilibrium* if it is nonprohibitive and maximizes $W$ among all nonprohibitive pairs.
- **Agreements.** Before the state is realized, an agreement may constrain either, both or neither of $\tau$ and $s$. Each constraint is a separate equality prescribing the instrument as a function of a specified subset of the state variables, possibly empty. The cost is $c_s n_s + c_p n_p$, counting each of the $n_s$ distinct state variables only once across the $n_p$ constrained instruments.
- **Home's choice.** In a realized state, a proposed pair qualifies as Home's choice under the agreement if it is nonprohibitive, satisfies the agreement and maximizes $W$ among all nonprohibitive pairs satisfying the agreement in that state. A rule assigning a pair to every state qualifies as a *choice rule* if its pair meets these conditions almost surely.
- **Optimality.** An agreement together with a choice rule under it is *optimal* if the resulting global welfare is integrable and $E W^g$ net of contracting costs is at least as high as for every agreement and choice rule with integrable global welfare, including alternative choices in case of ties.

## Sources

- H. Horn, G. Maggi and R. W. Staiger, "Trade agreements as endogenously incomplete contracts", *American Economic Review* 100(1):394–419, 2010, <https://doi.org/10.1257/aer.100.1.394>: Section I (supply, preferences with externalities, instruments and the price relationships (1), welfare functions, uncertainty, timing, the class of agreements and the contracting costs). (Read in the published version.)
