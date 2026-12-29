# A two-term estimate for the shifted operator form norm

**Lemma (Teschl, §2.3, equations (2.47)–(2.48), p. 77).** Let $T:D(T)\to H$ be a densely defined linear operator on a separable complex Hilbert space, with $\langle w,Tw\rangle\ge 0$ for all $w\in D(T)$. Write $I$ for the identity on $H$ and set $\|w\|_T^2=\|w\|_H^2+\langle w,Tw\rangle$ on $D(T)$. For all $u,v\in D(T)$,

$$
\|u\|_T^2\le \|u\|_T\,\|u-v\|_T+\|(T+I)u\|_H\,\|v\|_H.
$$

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Separable space](../../../../../Topology/topological-spaces/topological-bases-and-countability-axioms/separable-space.md)
- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Shifted norm of a semibounded Hermitian form](shifted-norm-of-a-semibounded-form.md)

## Proof depends on

- [A densely defined operator is symmetric exactly when its quadratic form is real](../../../symmetric-and-closed-unbounded-operators/symmetric-iff-real-quadratic-form.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Proof

Nonnegativity makes the quadratic form real, so $T$ is symmetric. In the shifted inner product $(x,y)_T=\langle x,(T+I)y\rangle$ on $D(T)$, split the second argument as $u=(u-v)+v$. Symmetry gives

$$
\|u\|_T^2=(u,u-v)_T+\langle (T+I)u,v\rangle.
$$

Apply Cauchy–Schwarz in the shifted inner product to the first term and in $H$ to the second.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, §2.3, equations (2.47)–(2.48), p. 77; §1.2, p. 48 (standing separability convention).
