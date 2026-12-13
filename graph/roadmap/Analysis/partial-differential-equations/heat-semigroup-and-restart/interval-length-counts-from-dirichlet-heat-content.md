# Interval length counts from Dirichlet heat content

Let an open subset of the line have finite total length $L>0$. Its component intervals have lengths $\ell_j>0$, repeated with multiplicity, with $\sum_j\ell_j=L$. Start each interval at temperature one and hold **both** endpoints at zero for positive times, with the same known diffusivity $\kappa>0$. The initial condition is in $L^2$; no compatibility with the endpoint values at time zero is required. Measure the total remaining heat $H(t)=\int u(t,x)\,dx$ for $t>0$. This is heat content, not the heat trace, nor free diffusion that can cross a gap and return.

The exact function $H$ determines every length with its multiplicity, but neither the gaps nor the order of the components. Set $b=\pi^2\kappa$ and let $\mathfrak m$ be the arithmetic Möbius function. Then

$$S(t):=\sum_j\ell_j e^{-bt/\ell_j^2}=\frac{\pi^2}{8}\sum_{k\ge1,\ k\ {\rm odd}}\frac{\mathfrak m(k)}{k^2}H(k^2t).$$

The right-hand side separates fundamental decay rates even when an odd harmonic of one interval coincides with a fundamental or harmonic of another.

For $0<D<1$ put $\alpha=(1-D)/2$, $N(x)=\#\{j:\ell_j>x\}$, and $Z_o(v)=\sum_{k\ge1,\ k\ {\rm odd}} k^{-v}$ for $v>1$. For every $A>0$ the following asymptotics are equivalent:

$$N(x)\sim A x^{-D}\quad(x\downarrow0),\qquad L-H(t)\sim A\,\frac{8}{\pi^2} Z_o(1+D)\,\Gamma(1-\alpha)b^\alpha\frac{D}{1-D}\,t^\alpha\quad(t\downarrow0).$$

Equivalently the inner boundary layer of thickness $\epsilon$ has length asymptotic to $2^{1-D}A\epsilon^{1-D}/(1-D)$. The equivalence concerns a finite **positive leading coefficient**, not merely the logarithmic decay exponent. It requires no regular spacing of the lengths or unproved converse from a Laplace asymptotic.

## Depends on

- [Sine basis functions on $[0, 1]$](../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/sine-basis-fun.md): on a component of length $\ell$, use local coordinate $0<x<\ell$. The Dirichlet modes are the scaled sine basis $\sqrt{2/\ell}\sin(k\pi x/\ell)$, $k\ge1$. Heat content is the inner product of the evolved constant with the same constant; a mode is weighted by the square of the constant's coefficient, not by its multiplicity alone.

## Proof depends on

- [Second derivative of a Dirichlet sine eigenfunction](../../ordinary-differential-equations/green-s-operator-of-the-dirichlet-laplacian-on-0/dirichlet-sine-iterated-deriv-two.md): for a nonzero separated solution $X(x)T(t)$, division of the heat equation by $XT$ where nonzero separates a time-only from a space-only quantity, giving $X''=-\lambda X$, $T'=-\kappa\lambda T$. At a time with $T\ne0$, both endpoint values force $X=0$ at those ends. The sine modes have $\lambda=(k\pi/\ell)^2$. The inner product of the constant with a normalized sine is zero for even $k$ and $2\sqrt{2\ell}/(k\pi)$ for odd $k$, by direct integration. Parseval for this basis gives $(8/\pi^2)\sum_{k\ {\rm odd}}k^{-2}=1$. Evolving each sine coefficient therefore gives, after summing all components,

$$H(t)=c_0\sum_{k\ {\rm odd}} k^{-2} S(k^2 t),\qquad c_0=8/\pi^2,$$

where sums over odd indices start at one. This applies to the $L^2$ initial profile on each interval by orthonormal expansion; the nonnegative content terms are bounded in total by $\sum\ell_j$. In particular $L=\lim_{t\downarrow0}H(t)$ by dominated convergence. All statements about component positions follow in the forward direction from this sum.
- [Möbius inversion formula for divisor sums](../../../NumberTheory/arithmetic-functions/multiplicative-functions/m-bius-inversion-for-arithmetic-functions/mobius-inversion.md): sum the last formula at times $k^2t$ with weights $\mathfrak m(k)/k^2$ over odd $k$. The double series is absolutely convergent since $|\mathfrak m(k)|\le1$, $0\le S\le L$ and $\sum k^{-2}<\infty$. Grouping by the product of the two odd indices leaves the coefficient $m^{-2}\sum_{k\mid m}\mathfrak m(k)$ at $S(m^2t)$, equal to one at $m=1$ and zero otherwise. This proves the stated inversion. The same pair of formulas holds for $P(t)=L-H(t)$ and $B(t)=L-S(t)$ in place of $H,S$: the forward weights sum to one and the same absolutely convergent inversion applies.
- [Laplace transforms at the nonnegative integers determine a finite measure on the half-line](../../harmonic-analysis/integral-transforms/laplace-transform/uniqueness-of-laplace-transforms-for-finite-nonn.md): the positive finite measure $\nu=\sum_j\ell_j\delta_{b/\ell_j^2}$ has Laplace transform $S$. Knowing $S$ on positive times and its limit $L$ at zero determines $\nu$ uniquely, even by its integer samples. Every atom at $s$ represents length $\sqrt{b/s}$ with multiplicity $\nu(\{s\})/\sqrt{b/s}$. Repetitions of a positive length are finite by summability. Thus rearranging the same intervals or changing the spaces between them cannot be distinguished, but no different length multiset has the same content.
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): odd harmonics can also be removed from a small-time asymptotic. For $0<\alpha<1/2$ and $K>0$,

$$ B(t)\sim K t^\alpha\quad\Longleftrightarrow\quad P(t)\sim c_0 Z_o(2-2\alpha)K t^\alpha.$$

For the forward implication the assumed limit and $0\le B\le L$ give $B(v)\le C v^\alpha$ for all $v>0$ for some finite $C$. Divide the forward series by $t^\alpha$ and dominate by $Ck^{-2+2\alpha}$. For the reverse implication use the same argument with $P$ and the inverse series (the signed coefficients have modulus at most $1/k^2$). At $s=2-2\alpha>1$, the absolutely convergent product of $Z_o(s)$ and $\sum_{k\ {\rm odd}}\mathfrak m(k)/k^s$ is one by the same divisor identity. This gives the reciprocal constant. Strict $D>0$ is needed for this summable majorant.
- [Fubini's theorem for iterated integrals](../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md): put $F(y)=\nu((y,\infty))$. Since $1-e^{-t\lambda}=\int_0^\lambda t e^{-tu}\,du$, Tonelli gives

$$ B(t)=\int_0^\infty e^{-z} F(z/t)\,dz.$$

If $F(y)\sim K_0 y^{-\alpha}$ at infinity, $K_0>0$, then $F(y)\le C y^{-\alpha}$ globally since $F\le L$. Dominated convergence with $z^{-\alpha} e^{-z}$ yields $B(t)\sim K_0\Gamma(1-\alpha)t^\alpha$ for $0<\alpha<1$. For the converse assume this last positive asymptotic. For $R>0$ define a probability on $[0,\infty)$ with density $e^{-z}F(Rz)/B(1/R)$. Its Laplace transform at $u\ge0$ equals $B((1+u)/R)/((1+u)B(1/R))$, hence tends to $(1+u)^{\alpha-1}$. Its exponential moment at $1/2$ is $2B(1/(2R))/B(1/R)$, bounded as $R\to\infty$.
- [Helly's selection theorem](../../../Probability/convergence-of-measures/helly-s-selection-theorem/helly-selection.md): the exponential bound gives uniform tightness along every sequence $R\to\infty$. Therefore a Helly subsequence of distribution functions has a probability limit; no mass escapes at infinity, and the measures are zero on the negative line. Integrals against bounded continuous tests converge along it by tail truncation and step approximation on compact intervals at continuity points. Its Laplace transform must equal $(1+u)^{\alpha-1}$. This is the transform of density $e^{-z}z^{-\alpha}/\Gamma(1-\alpha)$ by scaling Euler's integral; uniqueness of Laplace transforms identifies every subsequential limit. Thus integrals over intervals with positive endpoints converge, since the limiting distribution has no atoms.

For $0<\delta<1$ compare $F(R)/B(1/R)$ with the weighted averages of $F(Rz)/B(1/R)$ on $[1,1+\delta]$ and $[1-\delta,1]$, each weighted by $e^{-z}$ and normalized by the integral of that weight. The first is a lower bound, the second an upper bound by monotonicity. By interval convergence these averages tend to the corresponding averages of $z^{-\alpha}/\Gamma(1-\alpha)$. Sending $\delta\downarrow0$ squeezes $F(R)/B(1/R)$ to $1/\Gamma(1-\alpha)$ and proves $F(R)\sim K_0 R^{-\alpha}$. This monotonicity step recovers the actual tail, rather than just a smoothed transform.
- [Recurrence of the gamma function](../../special-functions/gamma-function/gamma-function-recurrence.md): in the preceding Laplace constants $\Gamma(1-\alpha)=\int_0^\infty e^{-z}z^{-\alpha}dz$. To return from the tail of $\nu$ to length counts, let $W(x)=\sum_{\ell_j\le x}\ell_j$. We have $F(y)=\sum_{\ell_j<\sqrt{b/y}}\ell_j$. If either the strict or the non-strict version of $W$ is asymptotic to $K_1 x^{1-D}$, then the other is too: sandwich by evaluating at $(1-\eta)x$ and $(1+\eta)x$ and let $\eta\downarrow0$. Hence $F(y)\sim K_1 b^\alpha y^{-\alpha}$ exactly when $W(x)\sim K_1 x^{1-D}$.

Layer counting gives $W(x)=\int_0^x N(u)du-xN(x)$, since the integral sums $\min(x,\ell_j)$. If $N(x)\sim A x^{-D}$ at zero, bounds $(1\pm\eta)A u^{-D}$ for all sufficiently small $u$ give $W(x)\sim A D x^{1-D}/(1-D)$ by integration. Conversely choose $B_0$ larger than every length. Integration by parts for the length-weight measure, or summation of $1/\ell=1/B_0+\int_{\ell}^{B_0}u^{-2}du$ over $x<\ell\le B_0$ with weight $\ell$, gives

$$ N(x)=\frac{W(B_0)}{B_0}-\frac{W(x)}x+\int_x^{B_0}\frac{W(u)}{u^2}\,du.$$

If $W(x)\sim K_1 x^{1-D}$, this last integral is asymptotic to $K_1 x^{-D}/D$: squeeze the part below any sufficiently small fixed cutoff by constant multiples of $u^{-1-D}$ and bound the remainder independently of $x$. Subtracting $W(x)/x$ leaves $N(x)\sim K_1(1-D)x^{-D}/D$. Combining the equivalences gives the exact stated constant, with $2-2\alpha=1+D$.

Finally the length within distance $\epsilon$ of an endpoint is $\sum_j\min(2\epsilon,\ell_j)=\int_0^{2\epsilon} N(u)du$. The asserted boundary-layer limit follows by integration. In reverse, if $J(x)=\int_0^xN$ has the indicated asymptotic $A x^{1-D}/(1-D)$, bound $N(x)$ below by the mean of $N$ on $[x,(1+\eta)x]$ and above by its mean on $[(1-\eta)x,x]$, for $0<\eta<1$. Taking limits of these difference quotients and then $\eta\downarrow0$ gives $x^D N(x)\to A$. This is inner boundary volume only: the ambient gaps are not heat observables.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=219), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §6.1.1, (6.1.1)–(6.1.9), printed pp. 209–210, for the single-interval heat problem and Dirichlet sine expansion. Deriving the separated time equation and the two spatial endpoint conditions is posed as an exercise in the unnumbered steps at (6.1.4), printed p. 209. The odd-harmonic inversion, length recovery and length-count/heat-deficit equivalence with its constants are deductions here.
