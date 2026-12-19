# Burdett-Mortensen equilibrium wage dispersion

With identical workers and firms, random on-the-job search and wage posting, the unique equilibrium offer distribution is continuous with connected support and no mass points, and firm size strictly increases with the posted wage.

**Setting.** Workers are identical with flow income $b$ when unemployed; firms are identical with productivity $p>b$ and post wages. Offers arrive at rate $\lambda_0>0$ to unemployed and $\lambda_1>0$ to employed workers, jobs end at rate $\delta>0$, workers accept any offer above their current value, and firms maximize steady-state profit flow $(p-w)\ell(w)$, where $\ell(w)$ is steady-state employment at wage $w$. Workers are risk neutral and use the zero-discount limit of their continuous-time discounted optimal-stopping problem. In that limit the reservation wage is

$$
R=\frac{(\delta+\lambda_1)^{2}b+(\lambda_0-\lambda_1)\lambda_1p}{(\delta+\lambda_1)^{2}+(\lambda_0-\lambda_1)\lambda_1},
$$

assumed to satisfy $R<p$.

**Theorem (Burdett and Mortensen 1998).** There is a unique steady-state equilibrium. Its wage-offer distribution is

$$
F(w)=\frac{\delta+\lambda_1}{\lambda_1}\left[1-\sqrt{\frac{p-w}{p-R}}\right],\qquad w\in[R,\bar w],\quad \bar w=p-(p-R)\left(\frac{\delta}{\delta+\lambda_1}\right)^{2},
$$

which is continuous, has connected support and no mass points. The earnings distribution is $G(w)=\delta F(w)/(\delta+\lambda_1(1-F(w)))$, and $\ell(w)$ is strictly increasing on $[R,\bar w]$.

## Expansion

- A mass point is unprofitable: a firm slightly above it gains a discrete set of workers at negligible extra cost; similarly gaps in the support are unprofitable.
- The lowest posted wage equals the reservation wage, and equal profit across the support gives $(p-w)\ell(w)=(p-R)\ell(R)$.
- Steady-state flows give $\ell(w)$ in terms of $F$, and solving the equal-profit identity yields the closed form and $\bar w$.
- The reservation wage formula follows from the unemployed worker's optimal stopping problem with offers drawn from the equilibrium $F$.

## Depends on

- [Frictional labor market with a matching function](frictional-labor-market-with-matching.md)

## Proof depends on

None.

## Sources

- [Burdett and Mortensen (1998), Wage Differentials, Employer Size, and Unemployment, International Economic Review 39, 257](https://doi.org/10.2307/2527292)
