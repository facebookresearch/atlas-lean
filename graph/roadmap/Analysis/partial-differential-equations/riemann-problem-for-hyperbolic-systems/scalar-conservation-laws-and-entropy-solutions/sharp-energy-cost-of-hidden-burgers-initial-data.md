# Sharp energy cost of hidden Burgers initial data

Work with periodic Burgers **potentials**: for a real Lipschitz initial potential $F$ of period $P>0$, the observed potential at time $T>0$ is the quadratic Hopf–Lax value

$$V(x)=S_TF(x)=\min_{y\in\mathbb R}\left(F(y)+\frac{(x-y)^2}{2T}\right).$$

All potentials are lifted periodically to the line, with their additive constants fixed by the observed values. The velocity is the spatial derivative of the potential. Write $E(F)=\int_0^P |F'|^2$, **twice** its kinetic energy per period. We ask how much initial energy a change invisible at time $T$ costs, and what uncertainty remains under a known energy budget.

Let $V$ be a reachable Lipschitz snapshot. Its least initial potential and its forced initial labels are

$$ B(y)=\max_{x\in\mathbb R}\left(V(x)-\frac{(x-y)^2}{2T}\right),\qquad K=\overline{\{x-TV'(x):V\text{ differentiable at }x\}}.$$

The gaps of $K$ are precisely $(x-TV'_-(x),x-TV'_+(x))$ at downward slope jumps of $V$, and the ancestors are exactly $F=B+h$ with $h$ periodic Lipschitz, $h\ge0$ and $h|_K=0$. **The slopes $B'$ and $V'$ have the same distribution** under uniform position over one period. Moreover every ancestor satisfies the exact identity

$$E(F)-E(V)=\int_0^P |h'|^2\,dy+\frac{2}{T}\int_0^P h\,dy.$$

Thus $B$ alone realizes the minimum initial energy, and the minimum is computable directly from the snapshot. No assumption that there are finitely many shocks is needed.

**Cost at a fixed label.** Fix $y$ in a lifted gap $(a,b)$ and require $F(y)=B(y)+q$, $q\ge0$. The smallest excess $E(F)-E(V)$ is

$$c_T(y-a,q)+c_T(b-y,q),\qquad c_T(\ell,q)=\begin{cases}
 2(2Tq)^{3/2}/(3T^2),&\ell\ge\sqrt{2Tq},\\
 q^2/\ell+q\ell/T-\ell^3/(12T^2),&0<\ell<\sqrt{2Tq}.
 \end{cases}$$

The unique minimizer has $h=0$ outside this gap modulo the period. On each side use $z\in[0,\ell]$ measured from its gap endpoint **towards** $y$. For $q>0$ put $d=\min(\ell,\sqrt{2Tq})$, $v=(z-\ell+d)_+$. Then

$$h(z)=v^2/(2T)+(q/d-d/(2T))v.$$

The profile detaches from the zero obstacle inside the side if $\ell>\sqrt{2Tq}$; otherwise it is pinned at the endpoint. For $q=0$ use $h=0$ everywhere. At a forced label only height zero is possible. With an excess budget $e\ge0$ the range at a gap label is the entire interval from zero to the unique height whose cost is $e$.

**Sharp uniform uncertainty.** For the family $S_TF=V$, $E(F)\le E(V)+e$, take the supremum of $\|F_1-F_2\|_\infty$ over all pairs in the family. If $K$ has no gaps, or $e=0$, the diameter is zero. Otherwise let $l$ be **half the length of a longest gap**, and set $e_*=4l^3/(3T^2)$. The diameter is

$$q_* =\begin{cases}
 (3T^2e/4)^{2/3}/(2T),&0<e\le e_*,\\
 \sqrt{l^4/(3T^2)+le/2}-l^2/(2T),&e>e_*.
 \end{cases}$$

For $e\le e_*$ it can be attained at exactly the labels at least $\sqrt{2Tq_*}$ from **both** endpoints of their gap. For $e>e_*$ only midpoints of longest gaps attain it. At each such label the pair consisting of $B$ and the cost minimizer at height $q_*$ is extremal. The pointwise upper bounds need not come from one profile attaining them all at once.

## Depends on

- [The Hopf–Lax formula](../../viscosity-solutions-of-hamilton-jacobi-equations/hopf-lax-is-viscosity-solution.md): the convex Hamiltonian $p\mapsto p^2/2$ has Legendre transform $v\mapsto v^2/2$. This gives the displayed potential evolution. The inverse problem here uses this specified forward map, not an arbitrary distributional weak solution of Burgers. The extrema defining $S_T$ and $B$ exist because the periodic data are bounded and the penalty is coercive. Translating the variable of optimization proves periodicity and preserves a Lipschitz bound for each envelope.

## Proof depends on

- [Subdifferential of a convex function](../../../convex-analysis-and-variations/subdifferential-calculus/convex-subdifferential.md): put $H(x)=x^2/2-TV(x)$. For $V=S_TF$, $H$ is the supremum over $y$ of $xy-y^2/2-TF(y)$, hence convex. Conversely suppose this $H$ is convex. The inequality defining $y\in\partial H(x)$ rearranges to $B(y)=V(x)-(x-y)^2/(2T)$, with the maximum attained at this $x$. Since every $x$ has a subgradient and $B(z)+(x-z)^2/(2T)\ge V(x)$ for all $z$, this proves $S_TB=V$. Thus convexity of $H$ also tests reachability.

Any ancestor satisfies $F\ge B$ by the minimum formula. Every minimizer for $S_TF(x)$ supplies a supporting affine function of slope $y$ to $H$ at $x$, and $F(y)=B(y)$ there. At differentiability points of $V$ the supporting slope is uniquely $x-TV'(x)$. Equality therefore extends by continuity to $K$. In the other direction, $F\ge B$ and $F=B$ on $K$ give $S_TF\ge V$ everywhere and equality at each differentiability point, hence everywhere by continuity.

For a finite convex function on the line the supporting slopes at $x$ form $[H'_-(x),H'_+(x)]$: use monotonicity of the left and right secant slopes in the supporting inequality. These intervals are ordered as $x$ increases. The endpoints are limits of derivatives at differentiability points from the corresponding sides (squeeze slopes between adjacent secants); corners are at most countable since the disjoint open slope intervals each contain a rational. Every $y$ occurs as a supporting slope somewhere by minimizing the coercive $H(x)-xy$. Consequently just the interiors of the nontrivial slope intervals are missing from $K$. Their endpoints are $x-TV'_-(x)$ and $x-TV'_+(x)$ in increasing order. The contact formula shows $B(y)=V(x)-(x-y)^2/(2T)$ throughout the closed interval. This works on the line even when a gap crosses the period cut.
- [Lipschitz functions are the absolutely continuous functions with bounded derivative](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/lipschitz-functions/lipschitz-with-iff-absolutely-continuous.md): to compare the two slope distributions, parametrize the **entire** graph $y\in\partial H(x)$ by $w=(x+y)/2$, rather than differentiating a labeling map across its jumps. For each $w$, minimize $H(x)+(x-2w)^2/2$. Strict convexity and coercivity give a unique minimizer $X(w)$, and the one-sided derivative inequalities there give $Y(w)=2w-X(w)\in\partial H(X(w))$. Conversely every supporting pair is obtained this way. Monotonicity of the graph and $X+Y=2w$ imply both $X,Y$ are nondecreasing and $2$-Lipschitz: if either coordinate decreased between ordered $w$'s the other could not increase. Both increase by $P$ on shifting $w$ by $P$, since $\partial H(x+P)=\partial H(x)+P$. Set $p(w)=(X(w)-Y(w))/T$, a periodic Lipschitz function.

At differentiability points of $V$ we have $V'(X)=p$, and at differentiability points of $B$ we have $B'(Y)=p$: in the latter case the smooth parabola indexed by $X$ touches $B$ from below at $Y$. Lipschitz functions are absolutely continuous on compact intervals and differentiable almost everywhere. On a period in $w$, $X$ pushes $X'(w)dw$ to ordinary length measure on the interval it traverses, and likewise for $Y$. Indeed the preimage of an interval between two attained values has integral of $X'$ equal to their difference by absolute continuity and monotonicity, and flat preimages of endpoints contribute zero. Interval testing suffices for all Borel sets. In particular the exceptional nondifferentiability points can be discarded with the **respective** weights, even where a parametrization has a plateau. For every continuous $g$ this yields, integrating each periodic expression over one period,

$$\int g(B')\,dy-\int g(V')\,dx=\int g(p)(Y'-X')\,dw=-T\int g(p)p'\,dw=0.$$

The last integral is the change over a period of a primitive of $g$ composed with $p$. This proves equality of distributions, in particular $E(B)=E(V)$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): for $F=B+h$ expand the energy difference from $B$. On each gap $B''=-1/T$, so integration by parts with $h=0$ at the endpoints gives $\int B'h'=T^{-1}\int h$ on that gap. On $K$ both $h$ and $h'$ vanish almost everywhere: at a differentiability point of $h$ in $K$ it is at a minimum. Cut a period at any point of $K$ and sum over its disjoint gaps. All integrands are absolutely integrable; in particular no curvature measure on the contact set needs to be multiplied by a derivative of $h$. This proves the excess formula and uniqueness at zero excess.

Fix a positive height in one gap. In the excess formula all other gaps have nonnegative costs and may be set to zero. The target label splits the gap into two independent intervals with values $0,q$ in the stated orientations. For one interval denote the displayed candidate by $f$. It is nonnegative, $C^1$ up to the endpoints, piecewise quadratic and has $f(0)=0$, $f(\ell)=q$. In its positive region $f''=1/T$; in a zero region $f''=0$, with matching first derivatives at any interior detachment point. For any other feasible $v$ on this interval the cost difference by integration by parts is

$$\int_0^\ell (v'-f')^2\,dz+2\int_0^\ell(1/T-f'')(v-f)\,dz\ \ge0.$$

The second integrand vanishes off the zero region and is nonnegative there. Equality forces $v=f$ by the first integral and common endpoint values. When $d<\ell$ the integral of $f'^2+2f/T$ is $2d^3/(3T^2)$. When $d=\ell$, write $f(z)=z^2/(2T)+cz$, $c=q/\ell-\ell/(2T)$; the integral is $2\ell^3/(3T^2)+2c\ell^2/T+c^2\ell$, giving the other expression for $c_T$. The two expressions agree at the transition. Gluing the two sides and extending by zero and periodicity gives a Lipschitz increment; the slope may jump at the peak or a pinned endpoint. Thus the minima really are achieved among the stated ancestors. Each side cost is continuous and strictly increasing from zero to infinity in $q$ for fixed $\ell>0$, so all the claimed pointwise heights are feasible under the budget and none greater are.

For fixed $q>0$, the derivative of $c_T(\ell,q)$ in $\ell<\sqrt{2Tq}$ is $-(q/\ell-\ell/(2T))^2$, strictly increasing to zero; thereafter the cost is constant. Thus the cost is convex and nonincreasing in side length and strictly convex below the transition. A gap of length $w$ needs at least $2c_T(w/2,q)$ for height $q$, by convexity, with equality at the midpoint or when **both** sides are on the constant branch. Longest gaps exist whenever there are gaps: their lengths per period are positive with finite sum, so a positive supremum is a maximum. The least cost anywhere is $2c_T(l,q)$. Inverting this scalar function gives the two displayed budget regimes. In the first regime it can be matched only by putting both sides on the constant branch, and in the second only at a midpoint with both sides equal to $l$. Finally any two admissible values at a label lie between $B$ and $B$ plus its height bound, and $B$ and a maximizing bump actually give that difference. This proves the uniform diameter, with all stated cases of attainment.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=361), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §12.1, (12.1.6), printed pp. 351–352, for the conservation form; (12.1.10) and (12.1.13), printed pp. 353–354, for the quadratic entropy and its inequality. The energy and inverse optimization statements here are deductions for the periodic quadratic Hopf–Lax evolution.
