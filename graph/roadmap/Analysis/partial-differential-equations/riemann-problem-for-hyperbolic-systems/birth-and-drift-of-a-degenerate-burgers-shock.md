# Birth and drift of a degenerate Burgers shock

For the periodic entropy solution of $u_t+(u^2/2)_x=0$, let the initial velocity $f$ be real and smooth with period $L>0$. Suppose $f'$ attains its strictly negative global minimum $-1/T$ at exactly one label $y_0$ modulo $L$. Assume that minimum has finite order $2m$, $m\ge1$. In a real lift write

$$ f(y_0+h)=f_0-h/T+A h^{2m+1}+B h^{2m+2}+O(h^{2m+3}),\qquad A>0,\quad f_0=f(y_0).$$

No zero-mean or reflection-symmetry assumption is made. The first breaking time is $T$. For all $t>T$ sufficiently close to $T$ there is exactly one shock per period. Lift its position $X(t)$ near $y_0+Tf_0$, put $\tau=t-T$, and define

$$s=\left(\frac{\tau}{tTA}\right)^{1/(2m)}.$$

The two minimizing initial labels $y_-<y_+$ at the shock are

$$ y_\pm=y_0+s\left(\mathord{\pm}1-\frac{(m+1)B}{m(2m+3)A}s+O(s^2)\right).$$

Thus the asymmetric correction moves both labels in the same direction. The position and the jump size $J=u(X(t)-,t)-u(X(t)+,t)$ satisfy

$$X(t)=y_0+t f_0+\frac{\tau s^2}{T}\frac{B}{(2m+3)A}+O(\tau s^3),\qquad J(t)=\frac{2s}{t}\big(1+O(s^2)\big).$$

In particular $B=0$ removes the displayed signed drift but not the leading shock. All error bounds and the interval $0<\tau<\tau_0$ are for the fixed datum and $m$, uniform in $t$ on that interval, for both labels and all simultaneous period translates. No uniformity over arbitrary data, nearly tied slope minima, or varying $m$ is asserted. The trajectory and jump measured through birth recover $y_0$ modulo the period, $m,A,B$, and $f_0$. One may replace the jump reading by the local quadratic entropy-loss rate.

## Depends on

- [Lax entropy condition for scalar conservation laws](scalar-conservation-laws-and-entropy-solutions/lax-entropy-condition-for-scalar-shocks.md): a Burgers shock is admissible when the left state exceeds the right state and the Rankine–Hugoniot speed lies between them. We count jumps of the entropy solution, not all portions of the folded characteristic curve.

## Proof depends on

- [The Hopf–Lax formula](../viscosity-solutions-of-hamilton-jacobi-equations/hopf-lax-is-viscosity-solution.md): let $F'=f$ on the line and minimize the action $S(y;x,t)=F(y)+(x-y)^2/(2t)$. This quadratic Hopf–Lax minimization is valid for an arbitrary mean: if $f$ has mean $c$, write $F(y)=cy+F_p(y)$ with $F_p$ periodic. Completing the square gives $S=F_p(y)+(x-ct-y)^2/(2t)+cx-c^2t/2$, reducing to a bounded Lipschitz potential. The action is coercive in $y$. Its label derivative is $(X_t(y)-x)/t$, where $X_t(y)=y+t f(y)$ is the characteristic position. At a unique smooth minimizing branch, differentiation in $x$ gives the velocity $(x-y)/t=f(y)$. Along this branch the characteristic solution is classical. We verify below the jump and entropy selection at the only tie, rather than interpreting every stationary point as a physical branch.

For $t<T$, $X_t'>0$ everywhere, so each $x$ has just one label. At $t=T$ the lift remains strictly increasing: its nonnegative derivative vanishes only at translates of $y_0$. The smooth characteristic slope $f'(y)/(1+t f'(y))$ is unbounded as $t\uparrow T$ at $y=y_0$, yet the map has a continuous inverse at $T$. Immediately after $T$ there are exactly two turning labels per period. Indeed $f'(y_0+h)=-1/T+(2m+1)Ah^{2m}+O(h^{2m+1})$, decreasing to its minimum from the left and increasing on the right by the corresponding differentiated Taylor expansion. Off any fixed small neighborhood of the minimum, compactness gives a positive gap in $f'+1/T$. The level $-1/t$ consequently has precisely two crossings for small positive $\tau$. Between them $X_t$ decreases; outside it increases. The interval between the corresponding turning *values* shrinks to a point and its distinct period translates are disjoint. This monotonicity and $X_t(y+L)=X_t(y)+L$ give exactly three roots of $X_t(y)=x$ in each open overlap of the branches and one outside the closures of those overlaps.

In an overlap only the two outer roots, denoted $l(x)<r(x)$, can minimize. Their action difference $S(r;x,t)-S(l;x,t)$ has $x$-derivative $(l-r)/t<0$. At the lower turning value this difference is strictly positive: its integral expression $t^{-1}\int_l^r(X_t(y)-x)dy$ has positive integrand between the simple root and the double root. At the upper turning value the sign is strictly negative by the reverse argument. Hence there is a unique switching point with equal actions, and the simple root remains the minimizer at each turning value. No other minimum can intervene on the lift. This gives the single shock and its determining equations: the two endpoints have the same characteristic position and the signed area between their characteristic curve and that level is zero.

**Rescaling the switching equations.** Put $v=(y-y_0)/s$ and $w=T(x-y_0-t f_0)/(\tau s)$. The rescaled characteristic position is

$$ Z_s(v)=\frac{T[X_t(y_0+sv)-y_0-tf_0]}{\tau s}=v^{2m+1}-v+(B/A)s v^{2m+2}+O(s^2).$$

Here $1/T-1/t=As^{2m}$, so $t=(1/T-As^{2m})^{-1}$. Taylor's formula with smooth remainder makes $Z_s$ a smooth function of $(s,v)$ across $s=0$; the displayed remainder and its $v$ derivative are uniform on each fixed bounded $v$-interval. Let $v_-<v_+$ denote the prospective endpoints. Solve

$$ Z_s(v_-)=Z_s(v_+)=w,\qquad \int_{v_-}^{v_+}(Z_s(v)-w)\,dv=0.$$

At $s=0$ the solution $(-1,1,0)$ has endpoint slopes $2m$. The first two linearized equations have coefficients $2m$ on their respective endpoints and $-1$ on $w$; the area equation has zero endpoint derivatives and coefficient $-2$ on $w$. The implicit function theorem therefore gives a smooth local solution. For positive small $s$ both slopes remain positive and the distinct labels lie in the same shrinking neighborhood of $y_0$. They are the two outer roots and their actions agree, so global uniqueness of the switch identifies this local solution with the entropy shock labels. Differentiating the area equation at zero yields

$$ 2w'(0)=(B/A)\int_{-1}^1 v^{2m+2}\,dv=\frac{2B}{(2m+3)A}.$$

Both endpoint equations then give $v_\pm'(0)=(w'(0)-B/A)/(2m)=-(m+1)B/[m(2m+3)A]$. Taylor expansion in $s$ proves the two label formulas and the signed position formula with their remainders.
- [Rankine–Hugoniot jump condition across a smooth shock curve](scalar-conservation-laws-and-entropy-solutions/rankine-hugoniot-jump-condition.md): the equality of actions selects a smooth shock curve for $t>T$ in the stated interval. Differentiating that equality along the curve uses only the partial derivatives $S_x=(x-y)/t$ and $S_t=-(x-y)^2/(2t^2)$, since both label derivatives vanish. Thus $X'$ equals the arithmetic mean of the two trace velocities, exactly the Burgers Rankine–Hugoniot speed. The smaller label minimizes on the left, the larger on the right, and the jump is $(y_+-y_-)/t>0$. This is an entropy shock; on smooth branches entropy is transported classically, and at this downward jump the convex entropy inequality holds by the chord condition for the convex Burgers flux. These solutions continue the pre-breaking branch: as $t\to T$ the minimizing labels tend to the unique labels at $T$ (coercivity and uniqueness, locally uniformly in $x$ by compactness). Hence there is no additional distributional jump in time. This also verifies entropy selection by the piecewise construction. Subtracting the two label expansions cancels the common term in $s^2$ and proves the claimed relative $O(s^2)$ jump error.

For quadratic entropy $u^2/2$ and flux $u^3/3$ the coefficient of the loss measure per unit time, not per unit curve arclength, is $D=J^3/12$: insert the arithmetic-mean shock speed in $X'[u^2/2]-[u^3/3]$ with brackets right minus left. Thus $D=(2/3)s^3t^{-3}(1+O(s^2))$; $J=(12D)^{1/3}$ is an equivalent reading.

**Recovering the initial jet.** Time is labeled and $T$ is the observed onset. Choose the continuous shock lift and put $X_T=\lim_{t\downarrow T}X(t)$. The limit of $(X(t)-X_T)/(t-T)$ is $f_0$, and $y_0=X_T-T f_0$ modulo $L$. The limit of $\log J(t)/\log(t-T)$ is $1/(2m)$. With $m$ now known,

$$ A=\lim_{t\downarrow T}\frac{t-T}{tT\,[tJ(t)/2]^{2m}},\qquad B=(2m+3)A\lim_{t\downarrow T}\frac{T[X(t)-X_T-(t-T)f_0]}{(t-T)s^2},$$

using the recovered $A$ to form $s$. Adding a period to the lift does not affect the result. The strength alone gives the leading degeneracy and scale; the signed trajectory correction supplies the next, asymmetric coefficient. This conclusion concerns the local jet, not the entire periodic datum.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=360), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §12.1, (12.1.1)–(12.1.3), printed p. 350, for characteristics; (12.1.6)–(12.1.8), printed pp. 351–352, for conservation and jump speed; (12.1.10)–(12.1.13), printed pp. 353–354, for the forward quadratic entropy jump and inequality. The sign check is posed as an exercise in Exercise 12.1.1, printed p. 353. The local birth, signed drift, error bounds and recovery of the initial jet are deductions here.
