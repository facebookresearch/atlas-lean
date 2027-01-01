# Costinot-Vogel matching and inequality comparative statics

With strictly log-supermodular productivity of skills in tasks, competitive equilibrium assigns skills to tasks positively assortatively through two differential equations, and likelihood-ratio shifts in task demand or skill supply move inequality pervasively.

**Setting.** Skills $s\in[\underline s,\bar s]$ have a continuous density $v(s)>0$ and total labor $L>0$; tasks $\sigma\in[\underline\sigma,\bar\sigma]$. A worker of skill $s$ produces $A(s,\sigma)>0$ units of task $\sigma$, with $A$ strictly log-supermodular and $C^{2}$. Final output is CES with elasticity $\varepsilon>0$, so task demand is $Y(\sigma)=B(\sigma)p(\sigma)^{-\varepsilon}Y$ with $B>0$ continuous, $\int B(\sigma)\,d\sigma=1$ if $\varepsilon=1$, and the price index normalized to one.

**Theorem (Costinot and Vogel 2010).** There is a unique competitive equilibrium. It is described by a continuous strictly increasing matching $M$ with $M(\underline s)=\underline\sigma$, $M(\bar s)=\bar\sigma$, and wages $w$, solving

$$
M'(s)=\frac{L\,v(s)\,A(s,M(s))}{Y\,B(M(s))}\left(\frac{w(s)}{A(s,M(s))}\right)^{\varepsilon},\qquad \frac{w'(s)}{w(s)}=\frac{\partial\log A(s,M(s))}{\partial s}.
$$

If task demand shifts to another such $B_1$ with $B_1/B$ strictly increasing, then $w_1(s')/w_1(s)>w(s')/w(s)$ for all $s<s'$; if skill supply shifts to a continuous density $v_1$ with $v_1/v$ strictly increasing, then $w_1(s')/w_1(s)<w(s')/w(s)$ for all $s<s'$.

## Expansion

- Log-supermodularity of $A$ and profit maximization imply positive assortative matching, as in the frictionless benchmark.
- Task market clearing over small intervals gives the matching equation; no arbitrage across skills gives the wage equation.
- Show existence and uniqueness by a shooting argument on the boundary conditions.
- Prove comparative statics by showing the new matching lies everywhere below or above the old one and integrating the wage equation.

## Depends on

- [Assignment economy of worker skills to jobs](skill-job-assignment-economy.md)

## Proof depends on

- [Becker supermodularity and positive assortative matching](becker-positive-assortative-matching.md)

## Sources

- [Costinot and Vogel (2010), Matching and Inequality in the World Economy, Journal of Political Economy 118, 747-786](https://doi.org/10.1086/655858)
