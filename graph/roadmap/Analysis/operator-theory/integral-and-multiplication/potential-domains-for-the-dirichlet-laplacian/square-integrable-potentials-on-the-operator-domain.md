# Square-integrable potentials on the Dirichlet operator domain

Let $A$ be the Dirichlet Laplacian on the unit interval and let $q\in L^2(0,1)$ be real. Then $D(A)\subseteq D(M_q)$, and multiplication by $q$ is relatively bounded with respect to $A$: there are constants $a,b\ge0$ such that

$$\|M_q u\|_2\le a\|Au\|_2+b\|u\|_2\qquad (u\in D(A)).$$

## Depends on

- [Dirichlet operator and potential domains on the unit interval](dirichlet-operator-and-potential-domains.md)
- [Normed vector space](../../../banach-spaces/normed-spaces/normed-space.md)

## Proof depends on

- [Exact Hilbert–Schmidt norm of a weighted interval Dirichlet inverse](../square-integrable-kernels/hilbert-schmidt-norm-of-a-weighted-dirichlet-inverse.md): $x(1-x)q$ is square integrable when $q$ is, so the weighted bound applies.
- [Sobolev embedding into continuous functions on bounded Lipschitz domains](../../../numerical-analysis/discretization-of-differential-equations/finite-element-methods/higher-dimensional-finite-element-methods/lagrange-elements-and-bramble-hilbert/sobolev-embedding-into-continuous-functions-on-lipschitz-domains.md): for $d=1$, each real or imaginary part of an $H^2$ function has a bounded continuous representative.
- [An essentially bounded multiple of an $L^2$ function is in $L^2$](../multiplication-operators-on-l/mem-lp-mul-of-mem-lp-top.md): use the bounded representative of $u$ as the multiplier of $q\in L^2$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=170), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.1, definition (6.1), p. 157, and the example immediately after Lemma 6.2, p. 158.
