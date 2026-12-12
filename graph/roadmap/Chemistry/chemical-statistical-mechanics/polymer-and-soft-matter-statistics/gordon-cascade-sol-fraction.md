# Gordon Cascade Theorem for the Post-Gel Sol Fraction

In the cascade (Galton-Watson) model of random bonding of $f$-functional units with bond conversion $p$, the sol fraction is $w_s=u^f$, where $u$ is the smallest root in $[0,1]$ of $u=1-p+pu^{f-1}$; thus $w_s=1$ for $p\le 1/(f-1)$ and $w_s<1$ beyond the gel point.

Let $f\ge 3$ be an integer and $p\in[0,1]$. Build a random rooted tree as follows: the root unit has $f$ bond sites, each reacted independently with probability $p$; each reacted bond leads to a new unit, which has $f-1$ further bond sites, each reacted independently with probability $p$, and so on, all choices independent. Equivalently this is a Galton-Watson tree whose root has $\mathrm{Bin}(f,p)$ children and every other vertex has $\mathrm{Bin}(f-1,p)$ children. The sol fraction $w_s(p)$ is the probability that this tree is finite (the weight fraction of units in finite molecules in the cascade model).

Let $u=u(p)$ be the probability that a given bond site of a non-root unit leads to only finitely many units, and let $v=u^{f-1}$ be the probability that the subtree rooted at a non-root unit is finite. Then:

1. $u$ is the smallest root in $[0,1]$ of $u=1-p+p\,u^{f-1}$, and $v$ is the smallest root in $[0,1]$ of $v=(1-p+pv)^{f-1}$.

2. The sol fraction is

    $$
    w_s(p)=u^f=(1-p+pv)^f .
    $$

3. If $0\le p\le \frac{1}{f-1}$, then $u=v=1$ and $w_s(p)=1$.

4. If $\frac{1}{f-1}<p\le 1$, then $0\le u<1$, hence $w_s(p)<1$; moreover $u>0$ (so $w_s>0$) if and only if $p<1$.

For example, for $f=3$ and $p>1/2$ one gets $u=(1-p)/p$ and $w_s=\big((1-p)/p\big)^3$.

## Context

Gordon's cascade formulation turned Flory-Stockmayer gelation theory into branching-process probability. The gel point $p_c=1/(f-1)$ is the criticality threshold of the branching process, and the post-gel sol fraction is a power of its extinction probability.

## Depends on

None.

## Proof depends on

None.

## Expansion

The offspring generating function of a non-root vertex is $g(s)=(1-p+ps)^{f-1}$, and the standard Galton-Watson theorem says the extinction probability is the smallest fixed point of $g$ in $[0,1]$; this gives the equation for $v$, and $u=1-p+pv$ follows by conditioning on whether the bond site reacted, which also yields $u=1-p+pu^{f-1}$. Independence of the $f$ root sites gives $w_s=u^f$. The mean offspring number is $(f-1)p$, so extinction is certain if and only if $(f-1)p\le 1$ (the offspring law is nondegenerate for $p\in(0,1]$ and $f\ge 3$, and $p=0$ is trivial). Required prerequisites: construction of Galton-Watson trees with a distinguished root law, the fixed-point characterization of extinction via convexity of $g$, and monotonicity of $u\mapsto u^f$.

## Sources

- M. Gordon, Good's theory of cascade processes applied to the statistics of polymer distributions, Proc. R. Soc. Lond. A 268 (1962) 240-256, [doi:10.1098/rspa.1962.0136](https://doi.org/10.1098/rspa.1962.0136)
