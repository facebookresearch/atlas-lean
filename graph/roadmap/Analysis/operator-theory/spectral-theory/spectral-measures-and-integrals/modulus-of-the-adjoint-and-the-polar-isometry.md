# The modulus of the adjoint and the polar isometry

Let $A$ be a closed densely defined operator on a separable complex Hilbert space $H$ with [polar decomposition](polar-decomposition-of-closed-operators.md) $A=UT$, $T=|A|$, and put $S=|A^*|=(AA^*)^{1/2}$. Then:

1. $A^*=TU^*$, where the composition has its natural domain $\{y\in H:U^*y\in D(T)\}$.
2. $S=UTU^*$ on the same domain. So $U$ maps $D(T)$ into $D(S)$ with $SUx=UTx$ for $x\in D(T)$, and $U^*$ maps $D(S)$ into $D(T)$ with $U^*Sy=TU^*y$ for $y\in D(S)$.
3. For every finite complex Borel function $g$ on $[0,\infty)$ and every $x\in H$, $x\in D(g(T))$ if and only if $Ux\in D(g(S))$, and then $g(S)Ux=Ug(T)x$.

## Depends on

- [Polar decomposition of a closed densely defined operator](polar-decomposition-of-closed-operators.md)
- [Densely defined Hilbert operators and their adjoints](../densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [Closedness of the adjoint, and the closure as the double adjoint](../../symmetric-and-closed-unbounded-operators/adjoint-is-closed-and-closure-is-double-adjoint.md), for $A^{**}=A$ and the self-adjointness of $UTU^*$
- [Exact domain of a composition of unbounded spectral integrals](../../integral-and-multiplication/composition-domain-for-unbounded-spectral-integrals.md), for the square of $UTU^*$
- [Arbitrary-Hilbert spectral resolution and measurable calculus](unbounded-self-adjoint-and-trace-class-operators.md), for the uniqueness of the spectral measure, which identifies the square root of $AA^*$
- [A bounded intertwiner carries the domain of each Borel function into the other](../partial-hilbert-operators/intertwining-operators-and-functional-calculus/bounded-intertwiners-of-unbounded-borel-functions.md), for item 3 with $U$ and with $U^*$

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, second edition, AMS Graduate Studies in Mathematics 157 (2014), §4.3, Theorem 4.10 and Corollary 4.11, printed p. 139, for the polar decomposition, as background.
- The statement in this form and its proof are derived here.
