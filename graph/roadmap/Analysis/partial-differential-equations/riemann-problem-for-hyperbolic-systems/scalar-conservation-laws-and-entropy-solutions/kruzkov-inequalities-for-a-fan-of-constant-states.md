# Kružkov inequalities for a fan of constant states

Let $f:\mathbb R\to\mathbb R$ be locally Lipschitz, let $m\ge0$, let $u_0,\dots,u_m\in\mathbb R$ and let $s_1<\dots<s_m$ be real numbers. Put $s_0=-\infty$ and $s_{m+1}=+\infty$, and let $u(x,t)=u_i$ for $s_it<x<s_{i+1}t$, $t>0$; on the finitely many rays $x=s_it$, a null set, $u$ takes any values in a bounded set, so that $u$ is bounded and measurable. Suppose that for $1\le i\le m$

1. the Rankine–Hugoniot condition $s_i(u_i-u_{i-1})=f(u_i)-f(u_{i-1})$ holds, and
2. the Oleinik chord condition holds: if $u_{i-1}<u_i$, then $f(k)\ge f(u_{i-1})+s_i(k-u_{i-1})$ for all $k\in[u_{i-1},u_i]$; if $u_{i-1}>u_i$, then $f(k)\le f(u_{i-1})+s_i(k-u_{i-1})$ for all $k\in[u_i,u_{i-1}]$.

Then for every $T>0$ the function $u$ is a [Kružkov entropy solution](kruzkov-entropy-solution.md) of $u_t+f(u)_x=0$ on $\mathbb R\times(0,T)$ with the initial data $u_0$ for $x<0$ and $u_m$ for $x>0$.

More precisely, for a single jump the Kružkov inequalities for all constants $k$ are equivalent to the two conditions. For $m=0$ the function is the constant $u_0$. For a concave $f$ the Oleinik condition holds for every increasing jump $u_{i-1}<u_i$, and for a decreasing jump exactly when $f$ is affine on $[u_i,u_{i-1}]$.

## Depends on

- [Kružkov entropy solution of a multidimensional scalar conservation law](kruzkov-entropy-solution.md), with $n=1$

## Proof depends on

- The divergence theorem for a polygonal region in the plane, for the integrals over the sectors

## Related results

- [Rankine–Hugoniot jump condition across a smooth shock curve](rankine-hugoniot-jump-condition.md), for a $C^1$ flux; here the condition appears as the case of the inequalities for $k$ outside the two states
- [Lax entropy condition for scalar conservation laws](lax-entropy-condition-for-scalar-shocks.md), whose oriented Oleinik condition, stated there for a $C^1$ or $C^2$ flux, is the chord condition here

## Expansion

Compare the statement with the treatment of shocks and the entropy condition for scalar conservation laws in the book of Evans cited below.

## Sources

- L. C. Evans, *Partial Differential Equations*, 2nd ed., American Mathematical Society, 2010, <https://doi.org/10.1090/gsm/019>, Section 3.4 (not read; unverified): background, for shocks, the Rankine–Hugoniot condition and the entropy condition.
- The statement in this form and its proof are derived here.
