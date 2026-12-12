# The domain of a Borel factorization through the polar isometry

Let $A$ be a closed densely defined operator on a separable complex Hilbert space, with polar decomposition $A=UT$, $T=|A|$. Put $S=|A^*|$. Suppose finite complex Borel functions $f,g$ on $[0,\infty)$ satisfy $g(t)f(t)=t$ outside a set of zero spectral projection for $T$. For the ordinary composition $C=g(S)U f(T)$,

$$
D(C)=D(f(T))\cap D(A),\qquad Cx=Ax\quad (x\in D(C)),\qquad \overline C=A.
$$

Thus the *unclosed* product equals $A$ exactly when $D(A)\subseteq D(f(T))$, for example when $|f(t)|\le c(1+t)$ on the spectrum. In general it can be a proper restriction.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): composition is on its natural domain: each step must have a value in the domain of the next.
- [Spectral integration against a projection-valued measure](../../operator-theory/spectral-theory/spectral-integration-against-a-pvm.md): in spectral coordinates the domain test for $f(T)$ is square integrability of the product by $f$; for complex $f$ the squared integrand involves $|f|^2$.

## Proof depends on

- [Polar decomposition of a closed densely defined operator](../../operator-theory/spectral-theory/polar-decomposition-of-closed-operators.md): put $M=(\ker A)^\perp$ and $N=\overline{\operatorname{ran}A}$. The restriction $V=U|_M$ is unitary onto $N$, and $U$ kills $M^\perp$. With the decompositions into these kernel and support spaces, $A$ acts as $VT|_M$ on its support and zero on its kernel. Taking adjoints gives $A^*|_N=(T|_M)V^*$, so $AA^*|_N=V(T|_M)^2V^*$ with the conjugated square domain, and $AA^*$ is zero on $N^\perp$. Taking the nonnegative square root shows $S|_N=V(T|_M)V^*$.
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../operator-theory/spectral-theory/separable-unbounded-spectral-multiplication.md): use multiplication coordinates $T|_M=M_t$ and transport them by $V$ to $N$. There $U$ is the identity between the coordinates. The first multiplication requires $f(t)x(t)$ square integrable; the second requires $g(t)f(t)x(t)$ square integrable. The latter is exactly the condition $x\in D(T)$ since the product is $t$ spectrally almost everywhere. The output is $UTx$. On $\ker A$ the finite value $f(0)$ adds no domain restriction and $U$ kills the vector. The claimed equality criterion follows, and the given growth bound ensures it by squaring and integrating.
- [Graph-norm criterion for closedness, and the closure as the smallest closed extension](../../operator-theory/symmetric-and-closed-unbounded-operators/graph-norm-and-smallest-closed-extension.md): for $x\in D(A)$ take $x_m=1_{\{t\le m,\ |f(t)|\le m\}}(T)x$. Both multipliers $t,f$ are bounded on this set, hence $x_m\in D(C)$. The omitted part of the graph norm squared is the integral of $1+t^2$ over the complementary set against the scalar spectral measure of $x$. It tends to zero by dominated convergence since $f$ is finite. Thus the restriction has graph dense in the closed graph of $A$. For strictness take $A e_j=j e_j$ on its maximal domain in $\ell^2(\{1,2,\ldots\})$, $f(t)=t^2$ and $g(t)=1/t$ for $t>0$, $g(0)=0$. The vector $x_j=j^{-2}$ lies in $D(A)$ but not in $D(f(A))$, since $(j x_j)$ is square summable and $(j^2x_j)$ is not.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=151), AMS Graduate Studies in Mathematics 157 (2014), §4.3, Theorem 4.10, Corollary 4.11, and Problem 4.9, printed p. 139. The Borel factorization is posed as an exercise in Problem 4.9. The natural-domain and closure qualifications here are deductions using the product-domain rule in §3.1, Theorem 3.2, (3.33), p. 104; the unqualified equality in the exercise need not hold for the unclosed composition.
