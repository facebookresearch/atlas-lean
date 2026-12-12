# Cerreia-Vioglio–Maccheroni–Marinacci–Montrucchio uncertainty averse preferences

Every preference over acts that is a monotone, continuous weak order, independent on lotteries and averse to uncertainty in the hedging sense is a quasiconcave minimum over priors of an index that increases in expected utility.

**Setting.** Let $S$ be a state space with algebra $\Sigma$, $X$ a convex set of consequences, $\mathcal{F}$ the simple acts with pointwise mixtures, and $\Delta$ the finitely additive probabilities on $\Sigma$. Axioms on $\succsim$: weak order; monotonicity; Archimedean continuity; risk independence (independence restricted to constant acts); nondegeneracy; uncertainty aversion: $f\sim g$ implies $\alpha f+(1-\alpha)g\succsim f$ for $\alpha\in(0,1)$.

**Theorem (Cerreia-Vioglio, Maccheroni, Marinacci and Montrucchio 2011).** The relation $\succsim$ satisfies these axioms if and only if there are a nonconstant affine $u:X\to\mathbb{R}$ and a linearly continuous quasiconvex $G:u(X)\times\Delta\to(-\infty,\infty]$, nondecreasing in its first argument and normalized by $\inf_{p\in\Delta}G(t,p)=t$ for every $t\in u(X)$, such that

$$
V(f)=\inf_{p\in\Delta}G\Bigl(\int u(f)\,dp,\,p\Bigr)
$$

represents $\succsim$. The normalization fixes the scale: without it $G\equiv0$ would represent total indifference, and $2G$ would represent the same relation as $G$. Given $u$, there is a unique minimal such $G$, namely $G(t,p)=\sup\{u(x_f):\int u(f)\,dp\le t\}$, where $x_f$ is a certainty equivalent of $f$.

**Conventions.** Maxmin, variational and multiplier preferences are special cases, and so are smooth ambiguity preferences whose second-order utility is concave. With a convex one, two opposing bets can each be preferred to their mixture, against uncertainty aversion.

## Expansion

- Use the von Neumann–Morgenstern theorem on constant acts to get $u$ and reduce $\succsim$ to a monotone, normalized, quasiconcave, continuous functional $I$ on simple $u(X)$-valued functions.
- Apply quasiconcave duality: $I(\varphi)=\inf_{p}G(\int\varphi\,dp,p)$ with $G(t,p)=\sup\{I(\psi):\int\psi\,dp\le t\}$.
- Show monotonicity restricts the dual variables to positive normalized functionals, that is, to $\Delta$, and derive minimality and uniqueness of $G$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Cerreia-Vioglio, Maccheroni, Marinacci and Montrucchio (2011), Uncertainty averse preferences, Journal of Economic Theory](https://doi.org/10.1016/j.jet.2011.05.006)
