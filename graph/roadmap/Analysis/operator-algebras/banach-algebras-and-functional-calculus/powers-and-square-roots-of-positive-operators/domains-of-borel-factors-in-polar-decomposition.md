# The domain of a Borel factorization through the polar isometry

Let $A$ be a closed densely defined operator on a separable complex Hilbert space $H$, with polar decomposition $A=UT$, $T=|A|$. Put $S=|A^*|$, and write $P_T$ and $P_S$ for the spectral measures of $T$ and $S$ on $[0,\infty)$. Suppose finite complex Borel functions $f,g$ on $[0,\infty)$ satisfy $g(t)f(t)=t$ for every $t$ outside a Borel set $Z$ with $P_T(Z)=0$. Here $f(T)$ is the spectral integral of $f$ against $P_T$: its domain $D(f(T))$ consists of the $x\in H$ with $\int|f|^2\,d\mu_x<\infty$, where $\mu_x(B)=\langle x,P_T(B)x\rangle$, and $f(T)x$ is the norm limit of $(f\,1_{\{|f|\le n\}})(T)x$ as $n\to\infty$. The operator $g(S)$ is defined in the same way from $P_S$. For the ordinary composition $C=g(S)U f(T)$, on its natural domain,

$$
D(C)=D(f(T))\cap D(A),\qquad Cx=Ax\quad (x\in D(C)),\qquad \overline C=A.
$$

Thus the *unclosed* product equals $A$ exactly when $D(A)\subseteq D(f(T))$, for example when $|f(t)|\le c(1+t)$ on the spectrum of $T$ for some constant $c\ge0$. In general it can be a proper restriction.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): composition is on its natural domain: each step must have a value in the domain of the next.
- [Polar decomposition of a closed densely defined operator](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md): the partial isometry $U$ and the operators $|A|=(A^*A)^{1/2}$ and $|A^*|=(AA^*)^{1/2}$.
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md): the spectral measures $P_T$, $P_S$ and the nonnegative square roots.
- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): the scalar measures $\mu_x$ and the truncation construction, used here for complex $f$ and $g$.
- [Closable operator and its closure](../../../operator-theory/symmetric-and-closed-unbounded-operators/closable-operator-and-closure.md): the closure $\overline C$.

## Proof depends on

- [Polar decomposition of a closed densely defined operator](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md)
- [The modulus of the adjoint and the polar isometry](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/modulus-of-the-adjoint-and-the-polar-isometry.md), for the intertwining $g(S)U=Ug(T)$ with equal domains
- [Exact domain of a composition of unbounded spectral integrals](../../../operator-theory/integral-and-multiplication/composition-domain-for-unbounded-spectral-integrals.md), for complex Borel functions, for the domain of $g(T)f(T)$
- [Core of a partial linear map](../../../operator-theory/spectral-theory/partial-hilbert-operators/core-of-a-partial-linear-map.md): $D(C)$ is a core of $A$
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)
- [Closable operator and its closure](../../../operator-theory/symmetric-and-closed-unbounded-operators/closable-operator-and-closure.md)

## Expansion

The form of $S$ and the intertwining relation have a page, and the domain of a product of Borel functions is on the graph; both are listed above. The core property and the example in $\ell^2$ are short and are proved in the description of this change. No further steps need pages.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=151), AMS Graduate Studies in Mathematics 157 (2014), §4.3, Theorem 4.10 and Corollary 4.11, printed p. 139, for the polar decomposition $A=U|A|$. The main result is derived here.
