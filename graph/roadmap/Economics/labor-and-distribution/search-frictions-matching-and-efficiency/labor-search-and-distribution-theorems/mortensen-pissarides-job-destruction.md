# Mortensen-Pissarides job creation and destruction equilibrium

With idiosyncratic productivity shocks, Nash bargaining and free entry, steady-state equilibrium is a unique pair of reservation productivity and market tightness, and higher unemployment income raises job destruction and lowers job creation.

**Setting.** Work in the frictional matching economy. A match produces $px$ with $p>0$ and idiosyncratic $x\in[0,1]$; new matches start at $x=1$, and at Poisson rate $\lambda>0$ a new $x$ is drawn from a continuous distribution $G$ on $[0,1]$. Wages are Nash bargained with worker weight $\beta\in(0,1)$, matches with $x<R$ are destroyed, and $q$ is continuous and strictly decreasing with $q(0^{+})=\infty$, $q(\infty)=0$. Assume

$$
\frac{\lambda p}{r+\lambda}\int_0^1x\,dG(x)<z<p.
$$

**Theorem (Mortensen and Pissarides 1994).** There is a unique steady-state equilibrium $(R^*,\theta^*)\in(0,1)\times(0,\infty)$ solving the job destruction and job creation conditions

$$
pR+\frac{\lambda p}{r+\lambda}\int_R^1(x-R)\,dG(x)=z+\frac{\beta}{1-\beta}\,c\,\theta,\qquad \frac{c}{q(\theta)}=(1-\beta)\frac{p(1-R)}{r+\lambda}.
$$

Moreover $R^*$ is strictly increasing and $\theta^*$ strictly decreasing in $z$, and steady-state unemployment $u=\lambda G(R^*)/(\lambda G(R^*)+f(\theta^*))$ is nondecreasing in $z$. It increases strictly when $G$ is strictly increasing between the two reservation productivities.

## Expansion

- Combine the Bellman equations with Nash bargaining to show the match surplus is linear and increasing in $x$, so separation follows a reservation rule with zero surplus at $R$.
- Free entry gives the job creation curve, along which $\theta$ strictly decreases in $R$ and vanishes at $R=1$.
- The left side of the destruction condition has slope $p(1-\tfrac{\lambda}{r+\lambda}(1-G(R)))>0$, so $\theta$ strictly increases in $R$; the bounds on $z$ give a sign change and a unique crossing.
- Raising $z$ shifts the destruction curve, raising $R^*$ and lowering $\theta^*$; unemployment rises because $G(R^*)$ rises and $f(\theta^*)$ falls.

## Depends on

- [Frictional labor market with a matching function](frictional-labor-market-with-matching.md)

## Proof depends on

None.

## Sources

- [Mortensen and Pissarides (1994), Job Creation and Job Destruction in the Theory of Unemployment, Review of Economic Studies 61, 397-415](https://doi.org/10.2307/2297896)
