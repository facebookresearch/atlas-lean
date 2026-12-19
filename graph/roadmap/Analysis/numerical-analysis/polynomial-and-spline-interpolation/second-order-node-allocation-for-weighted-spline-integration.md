# Second-order knot allocation for weighted spline integration

Fix $L>0$ and strictly positive smooth real $L$-periodic functions $p,w$. We want $I(f)=\int_0^L w(x)f(x)\,dx$ from $n\ge1$ point values of a real periodic locally absolutely continuous function with $\int_0^L p(x)|f'(x)|^2\,dx\le1$. There is no bound on the constant part of $f$. Let $e_n$ be the least worst-case absolute error, allowing deterministic adaptive node choices, repeated nodes and arbitrary reconstruction.

Use two increasing coordinates on the lifted circle, starting at zero:

$$dy=\frac{dx}{p(x)},\qquad q(y)=p(x)w(x),\qquad ds=q(y)^{2/3}dy,\qquad S=\int_0^L w(x)^{2/3}p(x)^{-1/3}\,dx.$$

The variable $y$ makes the energy unweighted. The variable $s$, of period $S$, determines how the knots should be spaced. Define $g(s)=q(y(s))^{1/3}$. With $p,w,L$ fixed, the optimum **squared** error has expansion

$$ e_n^2=\frac{S^3}{12n^2}-\frac{S^4}{120n^4}\int_0^S\!\left(\frac{g'(s)}{g(s)}\right)^2ds+o(n^{-4})\qquad(n\to\infty).$$

The derivative is with respect to $s$. The correction is strictly negative unless $pw$ is constant. Knots equally spaced in $s$ attain this expansion, not necessarily the exact finite-$n$ optimum. Every sequence of $n$-knot meshes attaining even the leading term has normalized counting measures converging to $ds/S$; equivalently the limiting density in physical position is $w^{2/3}p^{-1/3}/S$. For meshes optimal up to $o(n^{-4})$ in squared error, their gaps $h_i$ measured in $s$ satisfy $\sum_i(h_i-S/n)^2=o(n^{-3})$.

On any fixed nonempty mesh the optimal estimate is $I(l)$, where $l$ interpolates the sampled values linearly in $y$ on each gap, including the gap crossing zero. The sample weights are strictly positive and sum to $\int w$. If $F$ is a primitive of $q$ on the lifted $y$-line, the exact squared error is

$$ E^2=\sum_{J}\int_J(F-\bar F_J)^2\,dy,\qquad \bar F_J=|J|^{-1}\int_J F\,dy.$$

Here $J$ ranges over one period of gaps in $y$. The primitive itself need not be periodic; each gap variance is independent of its additive constant.

## Depends on

- [Quadrature rule](../numerical-quadrature/quadrature-rule.md): the weighted integral of the piecewise linear interpolant is a quadrature rule: its coefficients are integrals of the nonnegative nodal hat functions against $q\,dy$. Each hat is positive on a subinterval and the hats sum to one. For a single distinct knot use the constant interpolant. The target is an integral, not a normalized mean.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): write $f$ also for its expression in $y$. Then $I(f)=\int q f\,dy$ and the energy is $\int|f_y|^2dy$. On a gap $J$, $d=f-l$ vanishes at both ends, so $d_y$ has mean zero and is orthogonal to the constant slope of $l$. In particular $\sum_J\int_J |d_y|^2\le1$. Integration by parts yields $\int_J qd=-\int_J(F-\bar F_J)d_y$. Equivalently the zero-boundary solution of $-v''=q$ on $J$ has $v_y=-(F-\bar F_J)$; this is the fixed-interval Dirichlet problem used here.
- [Cauchy–Schwarz inequality in an inner product space](../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): Cauchy–Schwarz on all gaps gives error at most $E$. The bound is attained: set $d=0$ at the knots and take $d_y=-(F-\bar F_J)/E$ on each gap. These slopes integrate to zero on each gap, so the pieces join to a periodic absolutely continuous function of energy one. The strict positivity of $q$ ensures $E>0$. The inputs $d,-d$ give identical zero readings but integrals $E,-E$; no reconstruction can do better. For an adaptive strategy follow its all-zero answers, padding the resulting nodes to $n$ distinct knots if necessary. Those two extremizers on the padded mesh reproduce the whole zero branch inductively. Hence adaptivity gives no gain over the best $n$-knot mesh; a procedure taking no readings cannot bound the error on constants. The gap costs are continuous in knots even at coincident knots, with zero assigned to empty gaps. Taking the starting position on the circle and the ordered nonnegative gaps of total length one period gives a compact parameter space, so a minimizer exists. Splitting any positive gap strictly reduces its cost: the two new means of the strictly increasing $F$ differ, and subtracting the separate means subtracts their strictly positive between-group variance from the old cost. Thus an optimal mesh uses $n$ distinct knots.
- [Taylor's theorem with the Lagrange remainder](../../real-functions/differential-calculus/taylor-theorem-with-lagrange-remainder.md): the $s$ coordinate gives $F_s=g$ and $dy=v\,ds$ with $v=g^{-2}$, so the cost on an $s$-gap is $\min_c\int v(F-c)^2ds$. For a gap of length $h$ centered at $s_0$, write $D=F-F(s_0)$, $A=g'/g$, $B=g''/g$, with coefficients evaluated at $s_0$. Expanding in the centered variable $z=s-s_0$ gives $D=gz+g'z^2/2+g''z^3/6+O(z^4)$ and $v(s)=v+v'z+v''z^2/2+O(z^3)$. Using $\int z^2ds=h^3/12$, $\int z^4ds=h^5/80$ and the vanishing odd integrals, we obtain

$$\int vD^2 ds=\frac{h^3}{12}+\frac{h^5}{80}\left(\frac54 A^2-\frac23 B\right)+O(h^6),\qquad \frac{(\int vD\,ds)^2}{\int v\,ds}=\frac{h^5}{64}A^2+O(h^6).$$

Indeed the quartic coefficient before integration in the first expression is $v(g'^2/4+gg''/3)+v'gg'+v''g^2/2$. In the second, the quadratic coefficient of $vD$ is $v'g+vg'/2=-3g'/(2g^2)$. Subtraction cancels the $A^2$ term and leaves the cell cost $h^3/12+c(s_0)h^5+O(h^6)$, where $c=-g''/(120g)$. The bounds are uniform in the center for small $h$, by periodic smoothness and a positive lower bound on $g$; constants here and below may depend on the fixed weights and circumference. Summing on gaps of size $h_0=S/n$ gives $S^3/(12n^2)+h_0^4\int c\,ds+o(n^{-4})$ by uniform Riemann sums. Periodic integration by parts gives $\int g''/g=\int(g'/g)^2$.

It remains to compare with **all** meshes; equidistribution cannot be assumed to second order. The cell cost lies between two fixed positive multiples of $h^3$ even on large gaps. Indeed $v$ is bounded above and below, and the unweighted variance of $F$ on a gap is $(2h)^{-1}\int\!\int(F(s)-F(t))^2ds\,dt$; bound its difference quotient between $\min g$ and $\max g$. Any mesh whose squared error is $O(n^{-2})$ therefore has $\sum h_i^3=O(n^{-2})$ and $H=\max h_i=O(n^{-2/3})$. The uniform cell expansion applies, with total difference from $\sum h_i^3/12$ bounded by a constant times $H^2\sum h_i^3$.

For a mesh at least as good as the equal-$s$ mesh up to $o(n^{-4})$, write $\Delta=\sum_i h_i^3-nh_0^3=\sum_i(h_i-h_0)^2(h_i+2h_0)$. This is nonnegative, and comparison gives $\Delta\le C(H^2n^{-2}+n^{-4})$. If $H\ge2h_0$ then $\Delta\ge H^3/4$; division by $H^3$ contradicts the preceding bound for large $n$ because $H\ge2S/n$. Thus $H<2h_0$, $\Delta=O(n^{-4})$, and $\sum(h_i-h_0)^2=O(n^{-3})$. In particular $\max_i|h_i/h_0-1|=O(n^{-1/2})$. The correction on this possibly nonuniform mesh is now $\sum c(s_i)h_i^5=h_0^4(\int c\,ds+o(1))$, using uniform relative gap convergence and Riemann sums at the midpoints $s_i$. The summed remainder is $O(n^{-5})$. Since this correction agrees with that of the equal-$s$ grid, comparison once more gives $0\le\Delta=o(n^{-4})$. This proves both the optimal expansion and the stronger squared-gap statement, without requiring the equal grid to minimize at finite $n$.

For meshes attaining only the leading term, the earlier bound $H=O(n^{-2/3})$ suffices: $E^2=\sum h_i^3/12+o(n^{-2})$, and hence $\Delta=o(n^{-2})$. The same exact cubic identity gives $\sum(h_i-h_0)^2=o(n^{-1})$. Consequently $\sum|h_i-h_0|=o(1)$ by Cauchy–Schwarz. For any continuous periodic test its average over the knots differs from its integral against $ds/S$ by at most its modulus of continuity at $H$ plus its supremum norm times $S^{-1}\sum|h_i-h_0|$, comparing on each gap with its left endpoint. This proves the claimed limiting density. In the constant-$pw$ case $g$ is constant: the cell formula is exactly $h^3/12$ and equal gaps in $s$ minimize by the cubic identity.

## Related topics

- [Composite trapezoidal rule](../numerical-quadrature/trapezoidal-integral.md): for constant weights the interpolant integral reduces to the composite trapezoidal rule on the uniform optimal mesh.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=221), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.2, (6.1.15)–(6.1.16), printed p. 211, for the stationary inhomogeneous Dirichlet problem on a fixed interval. The optimal weighted spline rule, its gap variances, the two-term free-knot expansion, rigidity and adaptive lower bound are deductions here.
