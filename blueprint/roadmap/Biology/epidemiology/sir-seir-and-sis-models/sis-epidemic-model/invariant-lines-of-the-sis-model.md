# Invariant lines of the SIS model

This page is about the straight lines in the plane that the susceptible–infected–susceptible (SIS) epidemic system leaves invariant. It asks which lines the flow of the quadratic SIS system never crosses, for real parameters with $bm\neq0$.

**Setting.** For a population of constant size $k>0$ with births $mk$, per-capita death rate $m$, infectivity $b$ and recovery rate $c$, the susceptible–infected–susceptible (SIS) model is the quadratic planar system

$$\dot x=-bxy-mx+cy+mk,\qquad \dot y=bxy-(m+c)y,$$

with $x$ the susceptible and $y$ the infected part of the population. It is studied on the whole plane for $bm\neq0$.

Write $P(x,y)=-bxy-mx+cy+mk$ and $Q(x,y)=bxy-(m+c)y$ for the right-hand sides of the system. A non-constant polynomial $f(x,y)$ is invariant if $P\,\partial f/\partial x+Q\,\partial f/\partial y=Kf$ for some polynomial $K(x,y)$, called its cofactor. A curve $f(x,y)=0$, here a straight line, is invariant when the polynomial $f$ is invariant. So a solution that starts on an invariant line stays on it.

**Proposition.** Let $bm\neq0$. The lines $y=0$ and $x+y=k$ are invariant, and so is $x=k$ when $c=bk$.

## Sources

- Regilene D. S. Oliveira, Alex C. Rezende, "Global phase portraits of a SIS model", arXiv:1205.6015 (2012), Proposition 3.3, <https://doi.org/10.48550/arXiv.1205.6015>.
