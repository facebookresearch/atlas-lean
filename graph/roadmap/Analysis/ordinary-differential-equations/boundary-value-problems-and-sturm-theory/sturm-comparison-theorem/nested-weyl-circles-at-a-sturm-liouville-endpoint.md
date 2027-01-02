# Weyl circles at a Sturm–Liouville endpoint

Fix $c\in(a,b)$ and $z\in\mathbb C\setminus\mathbb R$. Let $1/p,q,r$ be real and locally integrable on $(a,b)$ with $p,r>0$ almost everywhere. Consider $-(pu')'+qu=zru$, using locally absolutely continuous representatives of $u$ and $u^{[1]}=pu'$. For two functions put $W_x(f,g)=f(x)g^{[1]}(x)-f^{[1]}(x)g(x)$, and for a solution set $[u]_x=W_x(u,\bar u)/(z-\bar z)$. Choose a fundamental pair $u_1,u_2$ with $W_x(u_1,u_2)=1$ and $[u_1]_c=[u_2]_c=0$. For $c<x<b$, the coefficients $m\in\mathbb C$ for which $[u_2+m u_1]_x=0$ form a circle. Its center and radius are

$$
 M_x=-\frac{W_x(u_2,\bar u_1)}{W_x(u_1,\bar u_1)},\qquad R_x=\frac{1}{|z-\bar z|\,[u_1]_x},\qquad [u_1]_x=\int_c^x|u_1(y)|^2r(y)\,dy>0.
$$

As $x\uparrow b$ the circles tend either to a circle of positive radius or to a single point. The first case holds exactly when every solution of the equation is in $L^2((c,b),r\,dx)$; otherwise the limiting radius is zero.

## Depends on

- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): the solution and its quasi-derivative are absolutely continuous on compact subintervals. Equivalently they obey the first-order equations $u^{\prime}=u^{[1]}/p$ and $(u^{[1]})^{\prime}=(q-zr)u$ almost everywhere.
- [Wronskian](../../../calculus-in-normed-spaces/smooth-maps/iterated-derivatives-in-one-variable/wronskian.md): here the two columns used for the determinant are the solution states $(f,f^{[1]})$ and $(g,g^{[1]})$. Complex conjugation is applied only where displayed. A fundamental pair spans the complex solution space.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): right-endpoint square integrability means $\int_c^b |u|^2r\,dx<\infty$; the endpoint itself need not be a regular point of the equation.
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the bracket $[u_1]_x$ is the integral of $|u_1|^2r$ from $c$ to the cut $x$.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md): the coefficient hypothesis $p,r>0$ holds almost everywhere on $(a,b)$.

## Proof depends on

- [Sturm–Liouville initial data at an interior point](../sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/initial-data-at-an-interior-point.md): with $g=0$. Real data at $c$ give a normalized pair, and by uniqueness the pair spans the solution space.
- [Lagrange identity on an interior subinterval](../sturm-liouville-dirichlet-problem/boundary-data-for-sturm-liouville-operators/interior-lagrange-identity-in-quasi-derivatives.md): on $[c,x]$ with $f=g=u$ and $\tau u=zu$.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): the Lagrange identity on $[c,x]$ gives $[u]_x-[u]_c=\int_c^x |u|^2 r$. In the first-order equations the derivative of $W(u,\bar u)$ is $(z-\bar z)r|u|^2$ almost everywhere, fixing the sign even when $\Im z<0$. In particular $[u_1]_x>0$: were the integral zero, continuity and $r>0$ would give $u_1=0$ throughout the subinterval, contradicting the normalized determinant. Thus a nonzero solution with zero bracket at $x$ cannot be a multiple of $u_1$; up to scaling it has the stated coefficient form.
- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md): write $A=[u_1]_x$, $D=[u_2]_x$ and $B=W_x(u_2,\bar u_1)/(z-\bar z)$. The bracket of $u_2+m u_1$ is $A|m|^2+2\Re(\bar m B)+D$. Expanding the two-by-two determinants gives $|W_x(u_2,\bar u_1)|^2+W_x(u_1,\bar u_1)W_x(u_2,\bar u_2)=|W_x(u_1,u_2)|^2=1$. Hence $|B|^2-AD=1/|z-\bar z|^2$. Completing the square writes the bracket as $A(|m-M_x|^2-R_x^2)$. Distinct coefficients give linearly independent solutions because the pair is fundamental.
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md): the closed disks are the sublevel sets of the bracket at zero. They shrink with increasing $x$, since each solution’s bracket increases. Disk containment gives $|M_y-M_x|\le R_x-R_y$ for $c<x<y<b$, so the centers converge with the radii. If all solutions are square integrable, $[u_1]_x$ increases to a finite positive limit and the radius does not vanish. Conversely a positive limiting radius leaves two distinct coefficients in the limiting disk. For each, $\int_c^x|u_2+mu_1|^2r\le-[u_2+mu_1]_c$ at every cut; passage to $b$ gives square integrability. Their independence then gives it for the full solution space. This proves the alternative in its square-integrability form.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=242), AMS Graduate Studies in Mathematics 157 (2014), §9.2, Problem 9.9, printed pp. 230–231. The circle identity, radius and limiting alternative are posed as an exercise in Problem 9.9. For the coefficients and Wronskian convention see §9.1, (9.1)–(9.6), pp. 217–218; Theorem 9.9, pp. 227–228, gives the square-integrability characterization of the endpoint types.
