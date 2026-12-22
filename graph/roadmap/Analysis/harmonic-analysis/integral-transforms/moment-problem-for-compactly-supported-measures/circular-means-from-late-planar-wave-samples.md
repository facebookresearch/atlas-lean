# Late samples of a planar wave determine both circular means about the receiver

Fix a receiver $a\in\mathbb R^2$ and speed $c>0$. Let $u_{tt}=c^2\Delta u$ have smooth compactly supported real initial displacement $g$ and velocity $h$. From the exact values $u(a,t_j)$ on **any** positive sequence $t_j\to\infty$, one can determine both circular means

$$
 C_a f(r)=\frac1{2\pi}\int_0^{2\pi} f(a+r(\cos\theta,\sin\theta))\,d\theta,\quad r\ge0,\qquad f=g,h.
$$

Two initial pairs give identical samples for all sufficiently large $j$ if and only if both their circular means agree at every radius. In particular a single receiver determines both initial data if they are radial about it, but in general determines neither angular profile. This is exact uniqueness, not stability for noisy data.

## Depends on

- [Classical wave Cauchy problem in Euclidean space](../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/classical-wave-cauchy-problem.md): $u(\cdot,0)=g$ and $u_t(\cdot,0)=h$. Rescaling time changes the unit-speed equation to the displayed one.
- [Oriented interval integral](../../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md): the angular integral in the circular mean has ordinary angle measure, not arclength at radius $r$. At $r=0$ it gives $f(a)$.

## Proof depends on

- [Poisson’s formula for the two-dimensional wave equation](../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-equation-in-higher-dimensions/poisson-formula-by-descent.md): choose $R>0$ with both supports in the closed disk of radius $R$ about $a$. For $t>R/c$ the full supports lie inside the integration disk. The velocity contribution is $K_t h$ with $K_t f=(2\pi c^2 t)^{-1}\int f(y)(1-|y-a|^2/(c^2t^2))^{-1/2}\,dy$; the displacement contribution is $\partial_t K_tg$. Put $m_n(f)=\int |y-a|^{2n} f(y)\,dy$ and $b_n=4^{-n}\binom{2n}{n}$. For $s=1/t$ the trace has the convergent expansion $u(a,1/s)=(2\pi c^2)^{-1}\sum_{n\ge0} b_n c^{-2n}\{m_n(h)s^{2n+1}-(2n+1)m_n(g)s^{2n+2}\}$. Indeed the Taylor coefficients of $(1-z)^{-1/2}$ start at one and satisfy $b_{n+1}/b_n=(2n+1)/(2n+2)$. On compact subintervals of $|s|<c/R$, the integral and its time derivative may be expanded term by term: the moments have modulus at most $R^{2n}\|f\|_1$, leaving a geometric majorant even after differentiation. The derivative is $-s^2\partial_s$, explaining the even powers and the minus sign.
- [Compactly supported measures are determined by their moments](ext-of-forall-integral-pow-eq-of-compl-i.md): if the measured difference vanishes on the sequence, the series in $s$ vanishes identically near zero: a first nonzero coefficient would dominate after division by its power along $s_j=1/t_j\to0$. Each odd coefficient gives a velocity moment, each positive even coefficient a displacement moment. For each difference $f$ push the signed measure $f(y)\,dy$ forward by $y\mapsto |y-a|^2$. Its moments all vanish. The positive and negative parts are finite positive measures supported on $[0,R^2]$ with equal moments, hence are equal by compact moment determinacy. In polar coordinates $dy=r\,dr\,d\theta$ the pushforward has density $\pi C_af(\sqrt v)$ for $v>0$; it has no atom at zero. Continuity then makes the circular mean zero at every radius, including zero. Conversely equality of the two circular means gives all moments equal and hence identical tails. Non-uniqueness without radiality is explicit: $(y_1-a_1)\eta(|y-a|^2)$ for a smooth compactly supported nonzero bump $\eta$ on positive radii is nonzero but has every circular mean zero, and can be added to either datum.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=295), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §9.1.4, (9.1.15)–(9.1.16), printed pp. 285–286. The book derives the planar wave disk kernel by descent and differentiates the displacement contribution in time. The convergent inverse-time expansion and the sparse late-sample characterization of both circular means are deductions here.
