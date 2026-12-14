# Initial slopes from probed Burgers breaking times

Let $f$ be a smooth real initial velocity on the circle of circumference $2\pi$. For each labeled $p=(p_1,p_2)$ with $|p|\le R$, start an independent inviscid Burgers flow from $f_p(x)=f(x)-p_1\sin x+p_2\cos x$. Observe **only the first breaking time** $T(p)$, the endpoint of classical evolution, using $T(p)=\infty$ for a flow that never breaks. Neither the breaking position nor a terminal spatial profile is observed. The origin and orientation of the probing modes are calibrated.

Write $B(p)=1/T(p)$ with $1/\infty=0$, $n(x)=(\cos x,\sin x)$, and $h=-f'$. For a realizable record form the upper envelope

$$ U_R(x)=\min_{|p|\le R}\big(B(p)-p\cdot n(x)\big).$$

The velocity is uniquely determined up to an additive constant in the smooth class **if and only if** $\int U_R\,dm=0$, where $dm=dx/(2\pi)$. In this case $h=U_R$. Otherwise there are infinitely many different smooth slopes with the same record, even if one changes the slope only on a single open arc.

For a given slope the exact least sufficient probe radius is

$$ R_*(h)=\max_x\sqrt{h'(x)^2+\max(0,K(x))^2},\qquad K(x)=\sup_{y\ne x}\frac{h(y)-h(x)-h'(x)\sin(y-x)}{1-\cos(y-x)},$$

where $y\ne x$ is on the circle. Recovery in the smooth class holds for $R\ge R_*(h)$, including equality; the formula is nonlocal, and using only the limit $h''(x)$ in place of $K(x)$ can underestimate the required radius. The envelope is uniformly stable in the **reciprocal** time data, and there is an $L^1(dm)$ slope bound even for comparison with nonidentifiable records near an identifiable one. In contrast to the smooth class, in the real-analytic class every positive probe radius gives uniqueness modulo the constant, with no stability of analytic continuation asserted.

## Depends on

- [Classical `C¹` solution of a scalar conservation law](../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/scalar-conservation-laws-and-entropy-solutions/is-classical-c1-solution.md): until breaking the equation is $u_t+u u_x=0$. At label $y$ the velocity stays $f_p(y)$ and the spatial position is $y+t f_p(y)$. As long as $1+t f_p'(y)>0$ for all labels this degree-one lifted map has a smooth inverse, giving the classical solution. If $\min f_p'<0$, the velocity gradient $f_p'(y)/(1+t f_p'(y))$ diverges at a minimizing label as $t\uparrow-1/\min f_p'$. This proves the first-time formula without requiring a unique minimizing label. If the derivative never takes negative values, periodicity forces $f_p$ constant and the stated infinite-time convention applies. Consequently $B(p)=\max_x(h(x)+p\cdot n(x))$ in both cases. It is nonnegative since the maximand has mean zero. The mean velocity is unobservable, but any smooth mean-zero $h$ integrates to a periodic velocity, unique up to that constant.

## Proof depends on

- [Fenchel conjugate](fenchel-conj.md): view the function on the unit circle in $\mathbb R^2$ with value $-h(x)$ at $n(x)$ and value $+\infty$ off that circle. Its conjugate restricted to $|p|\le R$ is precisely $B$. The restriction matters: it need not provide a supporting plane at every label. The minimum defining $U_R$ is attained since $B$ is continuous (in fact $1$-Lipschitz). The envelope is continuous in $x$, by compactness of the probe disk or directly from $|p|\le R$.

**The contact criterion.** Every realizing $h$ lies below $U_R$. Equality at $x$ holds exactly if some allowed $p$ attains its forward maximum at $x$: equality in the envelope gives such a $p$, and conversely a maximizing probe gives the matching upper bound. Since $\int h\,dm=0$, the nonnegative continuous difference $U_R-h$ vanishes everywhere if $\int U_R\,dm=0$. Conversely if the envelope has positive mean, fix any realization $h$. On a compact subarc of an open interval where $U_R>h$ there is uniform positive slack. Add to $h$ any sufficiently small smooth bump of integral zero supported there, keeping the perturbed function at or below $U_R$. Its forward values cannot increase since $U_R(x)+p\cdot n(x)\le B(p)$ for every $p,x$. They cannot decrease either: for each $p$ at least one original maximizing label exists and every such label has zero slack and was left unchanged. This produces infinitely many smooth mean-zero partners. More generally the complete fiber consists of the smooth mean-zero $g\le U_R$ such that for each $p$ some $x$ satisfies $g(x)=U_R(x)=B(p)-p\cdot n(x)$, by the same maximum calculation. A negative envelope mean is impossible for a realizable record.

**Least sufficient radius.** At a maximizing label $x$, stationarity in the circle variable forces $p\cdot n'(x)=-h'(x)$. Write $p=a n(x)-h'(x)n'(x)$. Global contact is equivalent, for every $y$, to

$$ h(y)-h(x)-h'(x)\sin(y-x)\le a(1-\cos(y-x)).$$

Thus the permissible radial component is exactly $a\ge K(x)$. The smallest norm of such a probe is obtained by choosing $a=\max(0,K(x))$. The quotient extends continuously to the diagonal with value $h''(x)$ by Taylor's formula with a uniform remainder on the compact circle. Hence $K$ is finite, continuous and equal to the maximum of the extended quotient over $y$. Taking the maximum of the least contact norms over $x$ gives $R_*(h)$. If the budget is smaller, at least one label lacks a supporting probe and the previous strict-slack construction applies. This reasoning also covers $R=0$.

**Why local curvature is not enough.** On $[-\pi,\pi]$ take the even periodic valley $h_0(x)=1-\cos x$ for $|x|\le\pi/2$ and $h_0(x)=1+|x|-\pi/2$ elsewhere. Away from its top it satisfies $|h_0'|\le1$ and $h_0''\le\sqrt{1-(h_0')^2}$ wherever twice differentiable. At the identified point $\pi$ its slope jumps from $1$ to $-1$, so its distributional second derivative has the additional *negative* atom $-2\delta_\pi$; there are no slope jumps at $\pm\pi/2$. Convolve periodically with a nonnegative even smooth approximate identity and subtract the mean, obtaining $h_e$. Then $|h_e'|\le1$, and positivity of convolution and concavity of $v\mapsto\sqrt{1-v^2}$ on $[-1,1]$ give $h_e''\le\sqrt{1-(h_e')^2}$. In particular the local norm bound with $\max(0,h_e'')$ is everywhere at most one. Nevertheless, in the global constraint take $x=0,y=\pi$: $K(0)\ge(h_e(\pi)-h_e(0))/2\to(1+\pi/2)/2>1$. For small $e$ the identifiable radius exceeds one. The example is smooth and of mean zero after convolution, so it is an actual negative initial slope, not just a nonsmooth obstruction.

**Stability.** An error at most $\delta$ in the uniform norm of $B$ changes the infimum defining the envelope by at most $\delta$ uniformly. In particular if $h$ is identifiable and another smooth slope $g$ has reciprocal times within $\delta$, then $g\le U_{R,g}\le U_{R,h}+\delta=h+\delta$. Both slopes have mean zero, hence

$$\|g-h\|_{L^1(dm)}=2\int(g-h)_+\,dm\le2\delta.$$

If both records are identifiable the uniform slope error is at most $\delta$. These estimates concern labeled reciprocal times, not absolute errors in arbitrarily large breaking times.

**Analytic priors.** Suppose two real-analytic slopes $h,g$ give the same data on a disk of positive radius. At any interior probe $p$ choose any maximizing $x$ for $h$. For sufficiently small $a>0$ the probe $p+a n(x)$ is still in the disk and its value is exactly $B(p)+a$. To attain this same value for $g$, a label $y$ must simultaneously maximize $g(y)+p\cdot n(y)$ and satisfy $n(x)\cdot n(y)=1$. Thus $y=x$ on the circle and $g(x)=h(x)$. If $h-g$ were not identically zero it would have only finitely many zeros on the compact analytic circle. Every interior probe would then maximize at one of these finitely many labels, and so would lie on one of the finitely many straight lines $p\cdot n'(x)=-h'(x)$. They cannot cover an open disk. Therefore the slopes coincide. The smooth slack perturbations above do not contradict this conclusion because a nonzero real-analytic change cannot be supported on a proper arc.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=360), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §12.1.1, (12.1.1), (12.1.3) and (12.1.6), printed pp. 350–351, for the forward transport equation, characteristics and conservation form. The probing experiment, inverse envelope, sharp budget, stability and analytic uniqueness are deductions here.
