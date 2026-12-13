# Stationary current through periodic two-height barriers

On a circle of length $L$, let $E$ be the union of $n\ge1$ disjoint high arcs separated by positive low gaps. Their cyclic lengths are $a_i,b_i>0$, with $\sum_i a_i=p$, $\sum_i b_i=q$ and $p+q=L$. Set $V=H\mathbf1_E$ with height $H>0$. Use ordinary length, unit diffusivity and a constant positive tilt $F$. The **model hypothesis**, including its interface convention, is that $u=e^V\rho$ is continuous, absolutely continuous over the period, and periodic, and the stationary current $j$ is constant with

$$j=e^{-V}(Fu-u')\quad\text{almost everywhere},\qquad \int_0^L\rho(x)\,dx=1.$$

Thus the density itself generally jumps. On an arc of constant height the law reads $j=F\rho-\rho'$. No product of a delta distribution with a discontinuous density is used. A unique normalized positive stationary density exists (endpoint values at the jumps are immaterial).

**Optimal arrangement.** Write $\eta=2(\cosh H-1)>0$, $k=F/2$, $A_*=n\tanh(kp/n)$, $B_*=n\tanh(kq/n)$. Then the least possible current at this tilt is

$$j_* = \left[\frac{L}{F}+\frac{2\eta}{F^2}\frac{A_* B_*}{A_*+B_*}\right]^{-1}.$$

The minimum is reached precisely when $a_i=p/n$ and $b_i=q/n$ for all $i$. Up to rotation and null sets, the same arrangement is the unique minimizer for **every** $F>0$.

For an explicit deficit, put $D(s)=\tfrac34 k^2\operatorname{sech}^2(ks)\tanh(ks/(2n))$ for $s>0$. Then

$$\frac1{j_*}-\frac1j\ \ge\ \frac{\eta}{2F^2n^2}\left[\tanh^2(kq)D(p)\sum_i(a_i-p/n)^2+\tanh^2(kp)D(q)\sum_i(b_i-q/n)^2\right].$$

This also bounds $j-j_*$ from below by $j_*^2$ times the right side. The deficit constants are not claimed optimal.

**What the force–current curve determines.** For known $L,p,H$, it determines the full circular overlap function $C(t)=\int_0^L\mathbf1_E(x)\mathbf1_E(x+t)\,dx$. Conversely equal overlap functions give identical curves. In particular the island count is

$$n=\lim_{F\to\infty}\frac{F^2}{\eta}\left(\frac1{j(F)}-\frac{L}{F}\right).$$

Recovery is of the overlap function, not of a labeled arrangement: translations and reflections always preserve these data.

## Depends on

- [The circle $\mathbb{R}/2\pi\mathbb{Z}$](../../../harmonic-analysis/fourier-series/convolutions-and-translates-on-the-circle/t.md): periodic positions and translations of sets are taken modulo $L$ (rescale the angular circle by $L/(2\pi)$). The indicator $\chi=\mathbf1_E$ records the high phase; interfaces have zero length and every arc and gap has positive length.
- [Weak solution of a divergence-form elliptic equation](../../../partial-differential-equations/weak-solutions-of-elliptic-equations/is-weak-solution-on.md): the auxiliary screened Poisson equation used below is $-w''+F^2w=\chi$ with periodic boundary conditions. Its weak identity is $\int_0^L(w'z'+F^2wz)=\int_0^L\chi z$ for real periodic $H^1$ tests. It is a tool for analyzing the current, not a replacement transmission law for $\rho$.

## Proof depends on

- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): the product of the smooth integrating factor with the absolutely continuous $u$ is absolutely continuous, so its almost-everywhere derivative can be integrated across the interfaces. The integrating factor $e^{-Fx}$ gives $(e^{-Fx}u)'=-j e^{-Fx}e^V$. Integrating over one period from $x$ and using periodicity gives

$$\frac{u(x)}j=\frac1{1-e^{-FL}}\int_0^L e^{-Ft}e^{V(x+t)}dt.$$

Indeed without dividing first, integration gives $u$ equal to $j$ times this expression, so zero current would force zero mass. The expression is periodic, positive and absolutely continuous: write the integral as $e^{Fx}\int_x^{x+L}e^{-Fy}e^{V(y)}dy$ and differentiate almost everywhere. Thus it constructs the solution for each current, and normalization fixes a unique $j>0$. Put $R=1/j$ and integrate $e^{-V}u/j$ over the circle. For each shift $t$, high-to-high and low-to-low pairs give factor one in $e^{V(x+t)-V(x)}$; each of the two opposite-phase transitions has length $p-C(t)$. Their factors $e^H$ and $e^{-H}$ therefore give

$$R=\frac{L}{F}+\frac{\eta}{1-e^{-FL}}\int_0^L e^{-Ft}[p-C(t)]\,dt.$$

This derives the excess resistance from the given model rather than assuming a barrier-crossing approximation.
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): the positive periodic kernel

$$K_F(t)=\frac{e^{-Ft}+e^{-F(L-t)}}{2F(1-e^{-FL})},\quad 0\le t\le L,$$

solves $-K_F''+F^2 K_F=0$ inside this interval, is continuous across the join and has derivative jump $-1$ there. Integration by parts on its smooth pieces thus gives one unit point source on the circle. Its convolution $w(x)=\int_0^L K_F(x-y)\chi(y)dy$ satisfies the displayed weak equation by interchanging the integrals, first for smooth tests, then for periodic $H^1$ tests by integration by parts or density. Indeed $w$ is continuously differentiable with a piecewise continuous second derivative $F^2 w-\chi$; all these integrals are finite. The weak equation has at most one solution since testing its homogeneous difference by itself gives zero derivative and zero $L^2$ norm. Since $C(t)=C(L-t)$ by change of variable, Fubini gives $F\int_0^L\chi w=(1-e^{-FL})^{-1}\int_0^L e^{-Ft}C(t)dt$. Consequently

$$R=\frac{L}{F}+\eta F\left(\frac{p}{F^2}-\int_0^L\chi w\right)=\frac{L}{F}+\eta F\min_{z\in H^1_{\rm per}}\int_0^L\big[(z')^2+F^2(z-\chi/F^2)^2\big]dx.$$

For the second identity expand the square and use the weak equation: replacing $w$ by $w+v$ adds exactly $\int[(v')^2+F^2v^2]$, and the value at $w$ is $p/F^2-\int\chi w$. This sign matters: an unrestricted trial function gives an **upper** bound for $R$, hence a lower bound for $j$.
- [Elements of H¹₀(0, 1) as primitives of square-integrable derivatives](../../../partial-differential-equations/weak-solutions-of-elliptic-equations/weak-h10.md): use the unrestricted interval $H^1$ characterization on that page, rescaled to $(0,L)$, with equal endpoint traces for periodicity. Continuous piecewise smooth trial functions with bounded piecewise derivative and matching period endpoints belong to this space; their derivatives need not match at the interfaces. To bound the variational minimum, restrict the trial functions to those with one common value $c/F^2$ at every interface. On a segment of length $d$ and indicator value $e\in\{0,1\}$, take

$$z(y)=\frac{e}{F^2}+\frac{c-e}{F^2}\frac{\cosh(F(y-d/2))}{\cosh(Fd/2)},\qquad 0\le y\le d.$$

The pieces join continuously and give a periodic $H^1$ trial. With $v=z-e/F^2$ one has $v''=F^2v$; integrating $(vv')'$ yields segment energy $2(c-e)^2\tanh(Fd/2)/F^3$. Let $A=\sum_i\tanh(ka_i)$, $B=\sum_i\tanh(kb_i)$. The trial energy is $2[(1-c)^2A+c^2B]/F^3$, smallest at $c=A/(A+B)$. It follows that $R\le L/F+(2\eta/F^2)AB/(A+B)$. For equal high lengths and equal low lengths, this trial is the actual solution. To check, its outward derivative at either end of a segment is $(c-e)\tanh(Fd/2)/F$. Across every interface the two outward derivatives sum to zero because $(c-1)\tanh(kp/n)+c\tanh(kq/n)=0$. Thus there are no point sources at the joins; the segment equations give the full weak equation and uniqueness gives $z=w$. No such matching was assumed for a general trial.

Write $f(x)=\tanh(kx)$ and $G(A,B)=AB/(A+B)$. Strict concavity of $f$ on $(0,\infty)$ gives $A\le A_*$, $B\le B_*$, with equality only at equal lengths within each phase; equivalently sum its strict supporting-line inequality at the phase mean. Since $G$ is strictly increasing in each positive argument, the previous bound proves the minimum current and all equality cases. An alternating cycle with those lengths is unique up to rotation.

For the quantitative version and $s\in\{p,q\}$, let $x_0=s/n$. Taylor's formula shows the tangent gap $f(x_0)+f'(x_0)(x-x_0)-f(x)$ for $0\le x\le s$ is $(x-x_0)^2\int_0^1(1-v)(-f''(x_0+v(x-x_0)))dv$. For $0\le v\le1/2$ the argument lies in $[s/(2n),s]$, so $-f''$ there is at least $2k^2\operatorname{sech}^2(ks)\tanh(ks/(2n))$. Integrating only over this half gives the lower bound $D(s)(x-x_0)^2$. Sum within each phase, where the linear terms cancel. Furthermore $A\ge\tanh(kp)$, $B\ge\tanh(kq)$ since $\tanh(x+y)\le\tanh x+\tanh y$ for nonnegative arguments. On the rectangle from $(A,B)$ to $(A_*,B_*)$, both coordinates are at most $n$. The derivatives $\partial_A G=B^2/(A+B)^2$ and $\partial_B G=A^2/(A+B)^2$ are therefore bounded below by $\tanh^2(kq)/(4n^2)$ and $\tanh^2(kp)/(4n^2)$ respectively. Integrating these derivatives and applying the two summed tangent gaps proves the reciprocal-current deficit. Finally $j-j_*=j j_*(1/j_*-1/j)$ and $j\ge j_*>0$.
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../../harmonic-analysis/integral-transforms/laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md): the exact resistance formula gives the Laplace transform of the nonnegative function $p-C(t)$ restricted to $0\le t\le L$ and extended by zero elsewhere. Its value at zero follows by continuity from positive forces. Equality of the measured curves therefore gives equal transforms at every nonnegative integer and hence equal finite measures. For this compact interval one may also substitute $y=e^{-t}$: the integer samples are the polynomial moments on $[e^{-L},1]$, and uniform approximation of continuous functions by polynomials gives uniqueness. As a translate of a union of $n$ arcs differs from it on length at most $2n$ times the absolute shift for small shifts, $C$ is continuous. Measure equality gives equality pointwise; the forward formula proves the converse.

For $0<t<\delta=\min_i(a_i,b_i)$, a shift by $t$ loses exactly $t$ at one end of each high interval without reaching the next one, so $p-C(t)=nt$. The part of the Laplace integral after $\delta$ is bounded by $p e^{-F\delta}/F$. Multiplying the part up to $\delta$ by $F^2$ gives $n[1-(1+F\delta)e^{-F\delta}]$. Since $1-e^{-FL}\to1$, this proves the island-count limit for each fixed design, without a uniform minimum-gap assumption across designs. The overlap function is invariant under rotation and reflection, which gives the stated ambiguity.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=28), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §1.4.2, Example 1.4.4, (1.4.8), printed p. 18, for ordinary diffusive flux and source-free conservation. The positive tilt and interface law are model hypotheses here. The screened-Poisson formula, optimal layout, deficit and force–current recovery statements are deductions here.
