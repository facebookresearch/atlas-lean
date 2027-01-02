# Skiba threshold in convex-concave growth

When production is convex at low capital and concave at high capital, optimal growth can split the state space at a critical stock: poorer economies run capital down toward zero, and richer ones converge to the high steady state. If the high steady state is not worth keeping, all economies run their capital down.

**Setting.** The planner maximizes $\int_0^\infty e^{-\rho t}u(c(t))\,dt$ subject to $\dot k=f(k)-c$, $c\ge0$, $k\ge0$, $k(0)=k_0>0$, with $\rho>0$. Assume $u$ is strictly increasing, strictly concave, of class $C^2$ on $(0,\infty)$ with $u''<0$ and $u'(0^+)=\infty$; $f$ is strictly increasing and of class $C^2$ on $[0,\infty)$ with $f(0)=0$, strictly convex on $[0,k_I]$ and strictly concave on $[k_I,\infty)$ for some $k_I>0$, and $\lim_{k\to\infty}f'(k)<\rho$. Assume further that

$$
f'(k)=\rho
$$

has exactly two positive solutions $k_\ell<k_I<k_h$, and that from every $k_0>0$ there is an optimal path with a finite value $V(k_0)$.

**Theorem (after Skiba 1978).** Every optimal path is constant, at $k_\ell$ or $k_h$, or strictly monotone with limit $0$ or $k_h$. Staying at $k_h$ gives $u(f(k_h))/\rho$, and there are two cases.

- (a) $V(k_h)>u(f(k_h))/\rho$. Then $k(t)\to0$ on every optimal path.
- (b) $V(k_h)=u(f(k_h))/\rho$. Then there is a critical stock $k_s\in(0,k_h]$ such that every optimal path from $k_0\in(0,k_s)$ satisfies $k(t)\to0$, and every optimal path from $k_0>k_s$ converges monotonically to $k_h$. From $k_0=k_s$ both a path to $0$ and a path to $k_h$ are optimal, unless $k_s$ is $k_\ell$ or $k_h$ and staying there is the only optimal path.

**Remark.** Case (a) does occur. Let $\rho=1$, $u(c)=\sqrt c$ and $f'(k)=2\exp(-100(k-1)^2)$, $f(0)=0$. Then $k_h>1$ and $f(k_h)<\sqrt\pi/5$, so staying at $k_h$ gives less than $0.6$. Consuming $1$ up to time $1$ and nothing afterwards is feasible from $k_h$ and gives $1-e^{-1}>0.63$.

## Depends on

None.

## Proof depends on

- [Global saddle-path stability of Ramsey-Cass-Koopmans growth](../../ramsey-cass-koopmans-growth/ramsey-saddle-path-stability-and-convergence.md)
- [Michel's vanishing Hamiltonian transversality condition](michel-hamiltonian-transversality.md)

## Expansion

- On an optimal path $k$ and $c$ are positive, and the canonical system $\dot k=f(k)-c$, $\dot c=\frac{u'(c)}{-u''(c)}\,(f'(k)-\rho)$ holds. If $f''\ne0$ at the two roots, $k_h$ is a saddle and $k_\ell$ is an unstable node or focus.
- By Michel's condition $\rho V(k)=h(k,c)$ along the path, with $h(k,c)=u(c)+u'(c)(f(k)-c)$. As a function of $c$, $h$ falls up to $c=f(k)$, where it is $u(f(k))$, and rises afterwards. So at each $k$ at most one optimal $c$ is below $f(k)$ and at most one above, and if $\rho V(k)=u(f(k))$, then $c=f(k)$ is the only one.
- If $\dot k=0$ at some moment, staying at that stock is optimal. Then it is a rest point, and the path is constant. All other optimal paths are strictly monotone.
- A path that rises from a stock $k_0\ge k_h$ would have falling consumption, starting below $f(k_0)$, and would be worse than staying at $k_0$. A path that rises to $k_\ell$ would have consumption above $f(k_\ell)>f(k)$, and one that falls to $k_\ell$ would have consumption below $f(k)$; both are impossible. This leaves the limits in the theorem. If some path converges to $k_h$, then $V(k_h)=u(f(k_h))/\rho$ by continuity. So in case (a) all paths that are not constant go to $0$; those from above pass $k_\ell$ with $c>f(k_\ell)$, and staying at $k_\ell$ is not optimal either.
- In case (b) let $B$ be the set of stocks from which an optimal path goes to $0$. With a stock it contains all smaller ones, and it does not contain $k_h$. It is not empty: otherwise all paths from $k_0<k_\ell$ would rise with falling consumption, so consumption would be bounded below as $k_0\to0$, although it is less than $f(k_0)\to0$. Put $k_s=\sup B$.
- On a stretch of an optimal path with $\dot k\ne0$, differentiating $\rho V(k)=h(k,c)$ gives $V'(k)=u'(c)$; at an end of the stretch this holds for the one-sided derivative. ($V$ itself need not be differentiable at a stock where the planner is indifferent.) So paths of both kinds cannot be optimal on a whole interval, and from below $k_s$ all optimal paths go to $0$. At $k_s$ take limits of the paths from both sides.

## Sources

- [Skiba, Optimal growth with a convex-concave production function, Econometrica 46 (1978)](https://doi.org/10.2307/1914229)
