# A periodic moving Dirichlet wall that amplifies every nonzero string state

For every wave speed $c>0$, period $P>0$ and $0<q<1$, there is a smooth positive $P$-periodic length $L(t)$ with $L(0)=cP/2$ and $\sup_t|L'(t)|<c$ having the following property. On $0<x<L(t)$ evolve the real wave equation $u_{tt}=c^2u_{xx}$ with $u(t,0)=u(t,L(t))=0$. For every initial state $(f,h)\in H^1_0(0,L(0))\times L^2(0,L(0))$, set

$$
 E(t)=\tfrac12\int_0^{L(t)} (|u_t(t,x)|^2+c^2|u_x(t,x)|^2)\,dx.
$$

There are coefficients $A,B\ge0$, given explicitly below from the initial state, for which

$$
 E(nP)=Aq^{-n}+Bq^n,\qquad A+B=E(0),\qquad n=0,1,2,\ldots .
$$

For **each fixed nonzero state**, both coefficients are positive and $q^nE(nP)\to A>0$. This is not a uniform lower growth estimate at rate $q^{-n}$. At each fixed $n\ge1$, the infimum and supremum of $E(nP)/E(0)$ over nonzero initial states are $q^n$ and $q^{-n}$ respectively; neither is attained. In particular some states lose energy over the specified $n$ periods. Since the length at $nP$ equals its initial value, the operator from the initial to the final state, in the norm $\sqrt{2E}$, has norm exactly $q^{-n/2}$.

## Depends on

- [Wave Energy](../../../partial-differential-equations/riemann-problem-for-hyperbolic-systems/linear-hyperbolic-and-symmetric-systems/wave-energy.md): integrate the wave energy density on the actual spatial interval at each time. A Dirichlet condition on a moving end fixes its displacement, not its spatial derivative; the boundary motion can do work.
- [Trace characterization of W^{1,p}_0(U)](../../../function-spaces/sobolev-spaces-and-variational-foundations/trace-characterization-of-zero-boundary-sobolev.md): the initial displacement has zero trace at both ends, whereas $h$ is the initial velocity with no boundary trace required. The finite-energy evolution is the extension of the classical evolution of compatible smooth states in the energy norm.

## Proof depends on

- [Blaschke factors](../../../complex-analysis/analytic-function-spaces/fibers-of-infinite-blaschke-products/blaschke-factor.md): let $I=[-P/2,P/2]$. For $s$ inside $I$ set $g(s)=(P/\pi)\arctan(q\tan(\pi s/P))$. Extend to the endpoints by continuity and then by $g(s+P)=g(s)+P$. It fixes $0$ and both endpoints of $I$. Its derivative is $q/(\cos^2(\pi s/P)+q^2\sin^2(\pi s/P))$ on each open translate. This positive smooth periodic expression has the same limits at the joins, so the extension is smooth everywhere and $q\le g'\le1/q$. With $z=e^{2\pi i s/P}$ and $a=(1-q)/(1+q)$ the half-angle formula gives $e^{2\pi i g(s)/P}=(z+a)/(1+az)$, including the endpoints by continuity. Thus $g$ is a lift of a disk automorphism on the circle. Define $F(s)=P+g(s)$ and prescribe the wall parametrically by

$$
 t=\tfrac12(s+F(s)),\qquad L(t)=\tfrac c2(F(s)-s).
$$

The time coordinate is strictly increasing with positive derivative and gains $P$ when $s$ gains $P$, hence is a smooth bijection onto the line with smooth inverse. The length is periodic and strictly positive: on $I$, $g$ maps the interior into the interior and fixes the endpoints, so $P+g(s)-s>0$. At $s=-P/2$ the time is zero and the length is $cP/2$. Differentiation gives $L'(t)/c=(g'(s)-1)/(g'(s)+1)$, of modulus at most $(1-q)/(1+q)<1$.
- [D'Alembert's formula for the wave equation on the line](../../../partial-differential-equations/wave-equation-on-the-line/d-alembert-s-formula.md): write the characteristic coordinates as $s=t-x/c$, $r=t+x/c$. At the left wall $r=s$; the prescribed right wall has $r=F(s)$ exactly. For a smooth wave the equation in these coordinates is $u_{sr}=0$, so it is a sum of a profile of $s$ and a profile of $r$. Indeed each vertical and horizontal slice of $s<r<F(s)$ is an interval since $F$ is increasing; slicing by $s+r\ge0$ still leaves intervals. Thus each first partial derivative depends on just one coordinate. The zero left trace identifies the two profiles with opposite signs, giving $u(t,x)=V(t-x/c)-V(t+x/c)$. For forward time the $r$ coordinate is nonnegative, where the left trace makes this identification. The zero right trace now says $V(F(s))=V(s)$ for $s\ge-P/2$. This is the characteristic return identity.
- [Fundamental theorem of calculus for absolutely continuous functions](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/fundamental-theorem-of-calculus/fundamental-theorem-of-calculus-for-absolutely-continuous-functions.md): on $I$ recover $w=V^\prime$ from the initial data by $w(-x/c)=(h(x)-cf^\prime(x))/2$ and $w(x/c)=(-h(x)-cf^\prime(x))/2$ for $0<x<cP/2$. Its integral on $I$ is $-\int_0^{cP/2} f^\prime(x)dx=0$. Conversely any real $w\in L^2(I)$ of mean zero has an absolutely continuous primitive $V$ with equal endpoint values. Its profile formula at zero recovers the initial displacement from its derivative and its value at zero, and recovers the velocity directly. Extend $V$ to $F^k(I)=I+kP$ by $V(y)=V(F^{-k}(y))$ using the primitive on $I$, for each integer $k$. The definitions agree at neighboring endpoints. This gives a locally absolutely continuous profile, with $V^\prime(F^k(s))=w(s)/(F^k)^\prime(s)$ almost everywhere on $I$. Additive constants in $V$ cancel from $u$.
- [Smooth compactly supported functions are dense in $L^p$](../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): smooth mean-zero profiles supported in the interior of $I$ produce smooth compatible waves: choose the primitive zero at both endpoints, so all pieces vanish near each join. These profiles are dense among the mean-zero $L^2(I)$ profiles. To see this, first discard tails near the two endpoints at arbitrarily small $L^2$ cost, extend by zero to the line, and approximate in $L^2$ by smooth compactly supported functions.
- [Smooth partitions of unity subordinate to a finite open cover](../../../distributions/test-function-partition-of-unity.md): multiply each approximation by a smooth cutoff supported in the interior and equal to one on the retained closed interval; a one-set partition there gives such a cutoff, taken between zero and one (or use a smooth plateau). To restore zero mean subtract its integral times a fixed smooth interior bump of integral one. The integrals tend to zero by Cauchy–Schwarz on the finite interval. For the resulting waves, differentiation of the two profiles gives $u_t=V^\prime(s)-V^\prime(r)$ and $cu_x=-V^\prime(s)-V^\prime(r)$. Consequently $E(t)=c\int_{t-L(t)/c}^{t+L(t)/c}|V^\prime(y)|^2dy$. On bounded time intervals the integration ranges meet only finitely many translates $F^k(I)$; on each, changing variables bounds the integral by $\sup_I 1/(F^k)^\prime$ times $\|w\|_2^2$. The same estimates for differences extend the flow and the identity to all finite-energy data. The initial parametrization is onto and $E(0)=c\|w\|_2^2$, so no states have been omitted.
- [Riemann invariants and characteristic coordinates for 2×2 hyperbolic systems](riemann-invariants-and-characteristic-coordinates.md): at $t=nP$ the energy interval is exactly $F^n(I)$. By the return identity its energy is $c\int_I |w(s)|^2/(F^n)^\prime(s)\,ds$. Since $g$ commutes with translation by $P$, $F^n(s)=nP+g^n(s)$. Iterating the half-angle identity on $I$ multiplies the tangent by $q^n$. Its derivative formula, also valid at the endpoints by continuity, reads

$$
 \frac1{(F^n)^\prime(s)}=q^{-n}\cos^2(\pi s/P)+q^n\sin^2(\pi s/P).
$$

Thus $A=c\int_I |w(s)|^2\cos^2(\pi s/P)ds$ and $B=c\int_I |w(s)|^2\sin^2(\pi s/P)ds$. Both weights are positive except at finitely many points, proving strict positivity for every nonzero state and the individual limit.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): for fixed $n\ge1$ the energy ratio is an average of the reciprocal derivative against $|w|^2/\|w\|_2^2$. Its essential lower and upper bounds are $q^n$ and $q^{-n}$. To approach either bound while keeping zero mean, take $w$ equal to $+1$ and $-1$ on the two equal halves of a short interval near the desired extremum, zero elsewhere. Shrinking toward an endpoint of $I$ gives the infimum; shrinking toward zero gives the supremum. The extremal sets have measure zero, proving nonattainment. Taking square roots gives the asserted state-operator norm; the energy ratio itself is not the state-norm ratio.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=56), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), §2.3.2, (2.3.2)–(2.3.7), printed p. 46, for traveling profiles; §2.6, Example 2.6.6, (2.6.21)–(2.6.27), printed pp. 72–73, for tracing profiles at the straight spatial Neumann wall in that example; §9.2.1, (9.2.2), printed p. 289, for the wave energy density and local law. The periodic Dirichlet wall, Möbius return map, exact repeated energy, strict individual growth asymptotic and sharp gain bounds are deductions here.
