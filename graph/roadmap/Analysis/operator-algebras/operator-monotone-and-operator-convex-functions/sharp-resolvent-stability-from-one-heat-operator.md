# Sharp resolvent stability from one heat operator

Fix $T,a>0$ and a nonzero complex Hilbert space. Let $A,B$ range over nonnegative self-adjoint operators on it, possibly unbounded, with no joint spectral resolution assumed. Suppose their heat operators at time $T$ satisfy $\|e^{-TA}-e^{-TB}\|\le\delta$. Put $c=aT$ and

$$
 \delta_0(c)=\min\left\{\tfrac12,\ e^{c/2}-1,\ \left(\frac{c^2}{4(1+c)}\right)^2\right\}.
$$

For $0<\delta\le\delta_0(c)$ the **exact worst-case operator-norm error** in the resolvent at $-a$ is

$$
 \sup_{A,B:\ \|e^{-TA}-e^{-TB}\|\le\delta}
 \|(aI+A)^{-1}-(aI+B)^{-1}\|
 =\frac{T}{aT+\log(1/\delta)}.
$$

For every earlier time $0<s<T$ and every $0<\delta<1$ the corresponding exact worst-case error for $e^{-sA}$ versus $e^{-sB}$ is $\delta^{s/T}$. Both bounds are uniform in the operators and the Hilbert space and are sharp already for scalar operators in the sense of a supremum. The threshold above is sufficient; it is not asserted to be the largest possible one. At zero heat discrepancy the resolvents and the generators coincide. Nevertheless for every positive tolerance there is **no finite uniform bound** on $\|A-B\|$ even if each generator individually is bounded and the two commute.

## Depends on

- [Spectral integration against a projection-valued measure](../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md): write $X=e^{-TA}$, $Y=e^{-TB}$. Bounded spectral multipliers of a nonnegative self-adjoint operator are defined on the whole space. In particular $X,Y$ are positive contractions; each is injective since the scalar multiplier $e^{-Tu}$ is strictly positive at every finite energy $u$, but zero may belong to its spectrum. For $0<x<e^c$ put $F(x)=T/(c-\log x)$ and set $F(0)=0$ by continuity. The pointwise identities $F(e^{-Tu})=1/(a+u)$ and $(e^{-Tu})^{s/T}=e^{-su}$ give $F(X)=(aI+A)^{-1}$ and $X^{s/T}=e^{-sA}$, and likewise for $B$. For instance approximate the outer continuous function uniformly by polynomials on $[0,1]$ and apply the spectral calculus to $A$; the multiplier $1/(a+u)$ takes vectors into $D(A)$ since $u/(a+u)$ is bounded. Thus the argument never needs to apply an unbounded logarithm to a vector. The resolvent $(aI+A)^{-1}$ determines the operator: its range is $D(A)$ and on that range its inverse is $aI+A$.

## Proof depends on

- [Stone–Weierstrass theorem for star subalgebras](../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md): the real polynomials on $[0,1]$ contain the constants and separate points. They therefore approximate each continuous outer function used above uniformly, so the polynomial identities pass to the operator-norm limit by the bounded spectral calculus.
- [Positive elements are the squares of positive elements](../powers-and-square-roots-of-positive-operators/nonneg-iff-exists-nonneg-and-eq-mul-self.md): inversion reverses the order of strictly positive bounded operators with bounded inverse. Indeed if $0<D\le E$ are bounded below, then $D^{-1/2} E D^{-1/2}\ge I$; its inverse is at most $I$ by one-operator spectral calculus. Congruence by $D^{-1/2}$ gives $E^{-1}\le D^{-1}$. Here positivity and its preservation under congruence can also be read from quadratic forms. For positive invertible $D$ one has

$$
 \log D=\int_0^\infty\big((1+t)^{-1}I-(D+tI)^{-1}\big)\,dt.
$$

For its scalar spectrum in $[m,M]$ with $m>0$, the integrals truncated at $R$ equal $\log x+\log((1+R)/(x+R))$ and tend to $\log x$ uniformly on that interval. Order reversal for shifted inverses now shows $\log D\le\log E$ if $D\le E$. Whenever the spectra are in $(0,e^c)$, $cI-\log E$ is strictly positive and bounded below. A second order reversal therefore gives $F(D)\le F(E)$. For $0\le D\le E$ with $\|E\|<e^c$, apply the result after adding $\varepsilon I$ to both, choosing $\varepsilon$ small enough to stay below $e^c$. Uniform continuity of $F$ on a compact subinterval of $[0,e^c)$ gives norm convergence to $F(D),F(E)$ as $\varepsilon\downarrow0$, proving the asserted operator monotonicity including zero. No pair of different operators was diagonalized together.
- [Projection-valued measures on a Hilbert space](../../operator-theory/spectral-theory/projection-valued-measures.md): to turn order into an error bound, let $f$ be increasing in operator order on $[0,1+\delta]$. The norm constraint implies $X\le Y+\delta I$ and $Y\le X+\delta I$. By order monotonicity and then spectral integration for $Y$ alone,

$$
 f(X)-f(Y)\le f(Y+\delta I)-f(Y)\le \left(\max_{0\le x\le1}[f(x+\delta)-f(x)]\right)I.
$$

Exchanging $X,Y$ gives the other side. For a bounded self-adjoint difference the two quadratic-form bounds give the same norm bound, since its spectrum is contained in the resulting symmetric interval. It is essential to control the scalar increment up to $1+\delta$, not just on the original spectra. The displayed argument does not hold for an arbitrary scalar increasing function.
- [Mean value theorem for real functions](../../real-functions/differential-calculus/mean-value-theorem.md): for $f=F$ the derivative is $T/[x(c-\log x)^2]$, whose derivative has sign $2-(c-\log x)$. Thus $F'$ decreases up to $e^{c-2}$ and increases thereafter. The increment $F(x+\delta)-F(x)$ takes its maximum over $0\le x\le1$ at one of the two endpoints: where both arguments are to the left of that turning point its derivative is nonpositive, and where both are to the right it is nonnegative. On the straddling interval the derivative $F'(x+\delta)-F'(x)$ is increasing. Hence there is no strict interior maximum larger than the endpoints, including when an entire piece is absent. Continuity handles $x=0$.

For the given threshold, $\log(1+\delta)\le c/2$ implies $1+\delta<e^c$ and

$$
 F(1+\delta)-F(1)=\frac{T\log(1+\delta)}{c(c-\log(1+\delta))}\le \frac{2T\delta}{c^2}.
$$

Also $\delta\log(1/\delta)\le(2/e)\sqrt\delta$ by maximizing $-u\log u$ for $0<u\le1$ with $u=\sqrt\delta$. Thus $2\delta(c+\log(1/\delta))\le2(c+1)\sqrt\delta\le c^2$, by the last term in $\delta_0$. The increment at one is at most $F(\delta)-F(0)$, so the order comparison yields the claimed resolvent upper bound.
- [Operator convexity of $t^p$ for $1 \le p \le 2$ (Loewner–Heinz)](convex-on-cfc-rpow.md): the earlier-time estimate needs the **monotone fractional-power** result, not operator convexity of powers above one. For $0<\theta<1$ define $K_\theta=\int_0^\infty t^{\theta-1}/(1+t)\,dt\in(0,\infty)$. Substitution $t=xu$ proves

$$
 x^\theta=K_\theta^{-1}\int_0^\infty t^{\theta-1}\frac{x}{x+t}\,dt\qquad(x\ge0).
$$

No evaluation of $K_\theta$ is required. On every $[0,M]$ the integrals converge uniformly since $x/(x+t)\le\min(1,M/t)$. They give the operator formula by spectral calculus. Now $D(D+tI)^{-1}=I-t(D+tI)^{-1}$ is increasing in $D\ge0$ for $t>0$ by inverse order, so $D^\theta$ is increasing in operator order as well. Its scalar increments decrease in the base point by scalar concavity; their maximum is $\delta^\theta$ at zero. Use the preceding two-sided comparison with $\theta=s/T$ on $[0,1+\delta]$ to obtain the upper bound.

For lower bounds take $X=\varepsilon I$, $Y=(\varepsilon+\delta)I$, with $0<\varepsilon<1-\delta$. These are heat operators of the bounded nonnegative scalar generators $A=-T^{-1}\log(\varepsilon)I$ and $B=-T^{-1}\log(\varepsilon+\delta)I$. Their heat discrepancy is exactly $\delta$. Sending $\varepsilon\downarrow0$ gives $F(\delta)$ and $\delta^\theta$ as limits of the two errors without using zero as a heat eigenvalue. The generator gap, by contrast, equals $T^{-1}\log(1+\delta/\varepsilon)$, which diverges. This construction at any $0<\delta<1$ also rules out a uniform finite bound for larger positive tolerances by inclusion. Finally, for $X=Y$ the bounded functional calculus gives equal resolvents and hence equal generators as noted above.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=114), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.1, (3.16)–(3.21) and Theorem 3.1, printed pp. 102–103, for integration of bounded spectral multipliers and its norm and product rules. The operator order arguments, the exact small-error resolvent modulus and threshold, the earlier-time modulus and the sharpness and instability examples are deductions here.
