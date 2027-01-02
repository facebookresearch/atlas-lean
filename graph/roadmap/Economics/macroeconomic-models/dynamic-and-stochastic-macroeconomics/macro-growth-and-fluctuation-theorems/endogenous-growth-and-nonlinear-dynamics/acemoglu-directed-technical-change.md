# Acemoglu strong bias of directed technical change

When innovation can be directed at technologies complementing either of two factors, an increase in the relative supply of a factor induces technical change biased toward it on every stable balanced growth path, and if substitution is high enough this induced bias overturns the usual fall in its relative price.

**Setting.** Two factors $L$ and $Z$ produce $Y=\big(\gamma Y_L^{\frac{\epsilon-1}{\epsilon}}+(1-\gamma)Y_Z^{\frac{\epsilon-1}{\epsilon}}\big)^{\frac{\epsilon}{\epsilon-1}}$ with $\gamma\in(0,1)$ and elasticity $\epsilon>0$, $\epsilon\ne1$; each intermediate aggregate uses its factor together with machine varieties of measure $N_L$ or $N_Z$ supplied by monopolists, with machine share parameter $\beta\in(0,1)$: $Y_L=L^{1-\beta}\int_0^{N_L}x_L(j)^\beta\,dj$ and $Y_Z=Z^{1-\beta}\int_0^{N_Z}x_Z(j)^\beta\,dj$, where every machine is produced at the same constant marginal cost. The derived elasticity of substitution between factors is $\sigma=1+(1-\beta)(\epsilon-1)$. Research is directed: scientists choose between the two machine lines, with innovation possibilities $\dot N_L=\eta_LN_L^{(1+\delta)/2}N_Z^{(1-\delta)/2}S_L$ and $\dot N_Z=\eta_ZN_Z^{(1+\delta)/2}N_L^{(1-\delta)/2}S_Z$ with state dependence $\delta\in(0,1]$. Technical change is biased toward $Z$ if it raises the relative marginal product of $Z$ at given factor supplies.

**Stability.** Write $R=N_Z/N_L$. The return to research on $Z$-machines relative to $L$-machines is proportional to $R^{\delta-1/\sigma}(Z/L)^{(\sigma-1)/\sigma}$. Assume that both lines do research on the balanced growth path and that this relative return falls when $R$ rises, that is $\delta\sigma<1$.

**Theorem (Acemoglu 2002).** On such a balanced growth path: (i) weak equilibrium bias: for every $\sigma\ne1$, an increase in $Z/L$ induces technical change biased toward $Z$; (ii) strong equilibrium bias: the long-run relative price $w_Z/w_L$ is strictly increasing in $Z/L$ if and only if

$$
\sigma>2-\delta,
$$

and strictly decreasing if and only if $\sigma<2-\delta$.

Since $(1-\delta)^2>0$ for $\delta<1$, some $\sigma$ satisfy both $\sigma>2-\delta$ and $\delta\sigma<1$. Without the condition $\delta\sigma<1$ both statements can fail: for $\delta=1$ and $\sigma=2$ a larger $Z/L$ lowers $R$ and $w_Z/w_L$ on the balanced growth path.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Solve for machine prices and profits: the monopoly price of a machine is a constant markup over its cost. So the demand for a machine and the profit from it are proportional to $p_L^{1/(1-\beta)}L$ in the first line and to $p_Z^{1/(1-\beta)}Z$ in the second, where $p_L$ and $p_Z$ are the prices of the intermediates. This gives a price effect and a market-size effect.
- Balanced growth requires equal returns to research in the two lines, which makes $R$ proportional to $(Z/L)^{(\sigma-1)/(1-\delta\sigma)}$.
- At given supplies $w_Z/w_L$ is proportional to $R^{(\sigma-1)/\sigma}(Z/L)^{-1/\sigma}$. The induced change of $R$ adds $\frac{(\sigma-1)^2}{\sigma(1-\delta\sigma)}>0$ to its elasticity with respect to $Z/L$, which gives (i). The whole elasticity is $\frac{\sigma-2+\delta}{1-\delta\sigma}$, which gives (ii).

## Sources

- [Acemoglu, Directed technical change, Review of Economic Studies 69 (2002)](https://doi.org/10.1111/1467-937x.00226)
