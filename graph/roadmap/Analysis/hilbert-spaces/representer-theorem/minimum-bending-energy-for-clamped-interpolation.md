# Minimum bending energy for a clamped profile with prescribed interior height and slope

Fix $L>0$ and $0<a<L$, and write $b=L-a$. Consider real $C^1$ profiles $f$ on $[0,L]$ with absolutely continuous derivative, $f''\in L^2(0,L)$, and $f(0)=f'(0)=f(L)=f'(L)=0$. Use squared norm $E(f)=\int_0^L |f''|^2\,dx$. For any $U,V\in\mathbb R$, the unique minimizer subject to $f(a)=U$, $f'(a)=V$ is

$$
 s(x)=\begin{cases}
 U H(x/a)+aV J(x/a),&0\le x\le a,\\
 U H((L-x)/b)-bV J((L-x)/b),&a\le x\le L,
 \end{cases}\qquad H(t)=3t^2-2t^3,\quad J(t)=t^3-t^2.
$$

Its energy is

$$
 12(a^{-3}+b^{-3})U^2+12(b^{-2}-a^{-2})UV+4(a^{-1}+b^{-1})V^2.
$$

In particular, the squared operator norm of height evaluation $f\mapsto f(a)$ in this space is $a^3b^3/(3L^3)$. Equality in $|f(a)|^2\le [a^3b^3/(3L^3)]E(f)$ holds exactly for the displayed profiles with $V=3(b-a)U/(2ab)$, including the zero profile.

## Depends on

- [Hilbert space](../inner-product-spaces-and-their-completions/hilbert-space.md): the inner product is $\int f^{\prime\prime}g^{\prime\prime}$. Indeed $f\mapsto f^{\prime\prime}$ identifies the space isometrically with the closed subspace of real $L^2(0,L)$ given by $\int g=\int(L-x)g(x)\,dx=0$: integrating twice from the left gives the inverse $f(x)=\int_0^x(x-y)g(y)\,dy$. The two constraints are precisely the two right endpoint traces, and are continuous by Cauchy–Schwarz. The same integral formulas make both interior evaluations bounded.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): $H(0)=J(0)=H^{\prime}(0)=J^{\prime}(0)=0$, while $H(1)=1$, $J(1)=H^{\prime}(1)=0$, $J^{\prime}(1)=1$. At $x=a$ both pieces therefore have value $U$ and increasing-coordinate derivative $V$: the minus in the right slope coefficient cancels the derivative of $(L-x)/b$. The pieces give a $C^1$ profile; its derivative is continuous and piecewise polynomial on two closed intervals, hence absolutely continuous with square-integrable derivative. For any competitor write $v=f-s$. At both ends of each segment $v=v^{\prime}=0$. Twice integrating by parts there yields $\int s^{\prime\prime}v^{\prime\prime}=[s^{\prime\prime}v^{\prime}-s^{\prime\prime\prime}v]+\int s^{(4)}v=0$, using the fundamental theorem for the absolutely continuous products and the fact that each piece of $s$ is cubic. No matching of its second derivatives across the knot was assumed or needed.
- [Projection onto Riesz representers with Pythagorean residual](exists-mem-span-norm-sq-add.md): the resulting orthogonality to the common kernel of the two evaluations realizes the projection onto the span of their Riesz representers: the orthogonal complement of that span is exactly the common kernel. Thus $E(f)=E(s)+E(f-s)$; equality forces $f-s$ affine, hence zero by the left clamped traces. For the energy evaluate the three integrals of $(H^{\prime\prime})^2$, $H^{\prime\prime}J^{\prime\prime}$ and $(J^{\prime\prime})^2$ on $[0,1]$, obtaining $12,-6,4$ from $H^{\prime\prime}=6-12t$ and $J^{\prime\prime}=6t-2$. Rescaling by the two lengths yields the stated expression. It equals $3L^3U^2/(a^3b^3)+(4L/(ab))(V-3(b-a)U/(2ab))^2$. Minimizing first over profiles with the two data and then over $V$ gives the bound for height alone. With $U=1$ and the minimizing $V$ the constructed profile attains it, proving the precise norm. The two nonnegative losses, the squared slope deviation and $E(f-s)$, must both vanish for equality, which proves the converse characterization.

## Related topics

- [The natural cubic spline minimizes curvature](../../numerical-analysis/polynomial-and-spline-interpolation/minimal-curvature-of-the-natural-cubic-spline.md): concerns interpolation of values under natural end conditions, rather than clamped ends and a prescribed interior derivative.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=147), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §4.2, Example 4.2.8, (4.2.35)–(4.2.36), printed p. 137, for the vanishing displacement and slope at both clamped ends. The two-piece interpolant, its minimum curvature energy and the sharp interior evaluation norm are deductions here; no claim about beam frequencies is needed.
