# Imaginary-axis resolvent remainders detect domains of powers

Let $A$ be self-adjoint on a separable complex Hilbert space $\mathcal H$, let $n\ge1$ be an integer, and suppose only $v\in D(A^{n-1})$, with $A^0=I$. Powers are iterated operators with their natural domains: $D(A^0)=\mathcal H$ and $D(A^{j+1})=\{w\in D(A^j):A^jw\in D(A)\}$. The modulus $|A|$ is given by the Borel functional calculus of $A$, and its powers $|A|^j$ are iterated in the same way. For $y>0$ set $z=iy$, $R(z)=(A-zI)^{-1}$, and form the remainder after the first $n$ known coefficients:

$$
S_n(y)=z^{n+1}\left(R(z)v+\sum_{j=0}^{n-1}\frac{A^jv}{z^{j+1}}\right).
$$

Then $\|S_n(y)\|$ increases non-strictly as $y$ increases. It stays bounded as $y\to\infty$ if and only if $v\in D(A^n)=D(|A|^n)$. In this case $S_n(y)\to -A^n v$ in Hilbert norm and $\sup_{y>0}\|S_n(y)\|=\|A^n v\|$. Otherwise the norms tend to infinity. For $n=1$ the test uses only $v$ and its resolvent, without any prior domain hypothesis.

## Depends on

- [Spectral integration against a projection-valued measure](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/spectral-integration-against-a-pvm.md)
- [Densely defined Hilbert operators and their adjoints](../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/unbounded-self-adjoint-and-trace-class-operators.md)

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)
- [Monotone convergence theorem](../../../../MeasureTheory/integration/monotone-convergence-theorem/monotone-convergence-integrals.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Expansion

A good expansion links:

- A page defining powers $A^j$ of an unbounded operator with their natural domains, and the modulus $|A|$ of a self-adjoint operator by the Borel functional calculus.
- Powers in the multiplication model: if $UAU^{-1}$ is multiplication by a real function $a$, then $v\in D(A^j)$ exactly when $a^jUv\in L^2$, and $UA^jv=a^jUv$.
- Equal domains of powers: $D(A^n)=D(|A|^n)$ for a self-adjoint operator $A$ and every $n\ge0$.
- The resolvent in the multiplication model: for non-real $z$, $R(z)$ is unitarily equivalent to multiplication by $1/(a-z)$.
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../../operator-theory/spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=123), AMS Graduate Studies in Mathematics 157 (2014), §3.1, for the conventions of the functional calculus: the domain of a Borel function of a self-adjoint operator, (3.26), printed p. 103. The main result is derived here.
