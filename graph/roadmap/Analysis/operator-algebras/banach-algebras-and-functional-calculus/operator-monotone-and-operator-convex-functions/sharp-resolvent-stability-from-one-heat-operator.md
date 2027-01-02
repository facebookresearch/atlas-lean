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

- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)

## Proof depends on

- [Stone–Weierstrass theorem for star subalgebras](../../../../Topology/function-spaces/stone-weierstrass-star-subalgebra.md)
- [Projection-valued measures on a Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/projection-valued-measures.md)
- [Mean value theorem for real functions](../../../real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Inversion reverses the order of positive invertible elements of a C⋆-algebra](../powers-and-square-roots-of-positive-operators/inv-le-inv.md)
- [The logarithm is operator monotone](cfc-log-le-log.md)
- [Real powers $x^p$ with $0 \le p \le 1$ are operator monotone](cfc-rpow-le-rpow.md)

## Expansion

A good expansion links:

- a page stating that for a nonnegative self-adjoint operator $A$ and $a>0$, the bounded Borel calculus of $u\mapsto1/(a+u)$ is the bounded inverse $(aI+A)^{-1}$, whose range is $D(A)$;
- a page stating that for a self-adjoint operator $A$, a bounded real Borel function $g$ with values in a compact interval $I$ and a continuous $F$ on $I$, the continuous functional calculus of $g(A)$ gives $F(g(A))=(F\circ g)(A)$;
- a page stating that if $f$ is operator monotone on positive operators with spectrum in $[0,1+\delta]$ and $X,Y$ are positive contractions with $\|X-Y\|\le\delta$, then $\|f(X)-f(Y)\|\le\max_{0\le x\le1}\big(f(x+\delta)-f(x)\big)$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=114), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §3.1, (3.16)–(3.21) and Theorem 3.1, printed pp. 102–103, for integration of bounded spectral multipliers and its norm and product rules. The main result is derived here.
