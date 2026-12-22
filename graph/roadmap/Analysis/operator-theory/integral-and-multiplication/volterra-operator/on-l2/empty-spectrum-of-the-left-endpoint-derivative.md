# The derivative with one endpoint fixed has empty spectrum

On $H=L^2((0,1);\mathbb C)$ let $H^1(0,1)$ be the space of $u\in H$ that have an absolutely continuous representative whose derivative $u'$ lies in $H$. Set $Au=u'$ with domain $D(A)=\{u\in H^1(0,1):u(0)=0\}$, where the trace uses the absolutely continuous representative. For every complex $z$, $A-zI:D(A)\to H$ is bijective and its inverse is bounded on $H$. Thus this densely defined, closed, unbounded operator has $\sigma(A)=\varnothing$. There is no boundary condition at $x=1$.

## Depends on

- [Spectrum and eigenvalues of a closed operator](../../../eigenvalue-inequalities/trial-space-estimates-for-self-adjoint-operators/spectrum-and-eigenvalues-of-a-closed-operator.md)
- [Densely defined Hilbert operators and their adjoints](../../../spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): closedness concerns the operator graph in the product Hilbert space.
- [The space $L^p$ of a measure](../../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the norm for inputs and outputs of each resolvent is the Hilbert norm on square-integrable classes.

## Proof depends on

- [Elements of H¹₀(0, 1) as primitives of square-integrable derivatives](../../../../partial-differential-equations/elliptic-equations/weak-solutions-of-elliptic-equations/weak-h10.md): use the one-dimensional $H^1$ primitive characterization, imposing only the left trace. For $g\in H$, its weighted primitive $\int_0^x e^{-zt}g(t)\,dt$ is absolutely continuous. Multiplying by $e^{zx}$ yields $u(x)=\int_0^x e^{z(x-t)}g(t)\,dt$ with $u(0)=0$ and $u^\prime=zu+g$ almost everywhere. Conversely, $(e^{-zx}u)^\prime=e^{-zx}g$ and the left trace force this solution.
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md): $|u(x)|\le e^{\max(0,\operatorname{Re}z)}\sqrt{x}\,\|g\|_2$, so $g\mapsto u$ is a bounded operator on $H$ and $u^\prime=zu+g\in H$. At $z=0$ the inverse is ordinary integration from zero. If $u_j\to u$ and $Au_j\to g$ in $H$, boundedness of this inverse gives $u=A^{-1}g$, proving closedness. For $u_j(x)=\sin(j\pi x)$ the derivative norm is $j\pi\|u_j\|_2$, proving unboundedness.
- [Smooth compactly supported functions are dense in $L^p$](../../../../../MeasureTheory/lp-spaces/density-of-smooth-functions-in-l/dense-has-compact-support-cont-diff.md): extend a given $L^2(0,1)$ vector by zero and approximate on the line by smooth compactly supported functions (both scalar parts). On the interval multiply each approximant by a smooth cutoff zero near $0$ and one outside a shrinking left neighborhood. For a fixed approximant this change tends to zero in $L^2$, and the modified functions lie in $D(A)$. This proves density.

## Related topics

- [Singular system of Volterra integration on an interval](singular-system-on-an-interval.md): integration from zero on $L^2(0,1)$ is the inverse at $z=0$; its own spectrum is $\{0\}$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=100), AMS Graduate Studies in Mathematics 157 (2014), §2.4. Problem 2.20, p. 88, is an exercise showing with this operator that an unbounded operator can have empty spectrum. The resolvent-set definition and the sign convention $R_A(z)=(A-zI)^{-1}$ are (2.69)–(2.71), p. 83.
