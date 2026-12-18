# Splitting off the kernel in the energy of an abstract wave

On a separable complex Hilbert space $X$ let $A$ be closed and densely defined, let $H=A^*A$ with domain $D(H)=\{v\in D(A):Av\in D(A^*)\}$, and let $K=\ker A$. Write $P$ for the orthogonal projection onto $K$ and $Q=I-P$. A classical solution of $u^{\prime\prime}+Hu=0$ is a twice norm differentiable function $u$ of time with values in $D(H)$ that satisfies the equation. For a classical solution with initial displacement $f\in D(H)$ and velocity $g\in D(A)$, the kernel part is

$$Pu(t)=Pf+tPg,\qquad Pu^\prime(t)=Pg.$$

The other part $Qu$ solves the wave equation for the injective nonnegative self-adjoint restriction of $H$ to $K^\perp$, with data $Qf,Qg$. The squared energy splits as

$$\|Au(t)\|^2+\|u^\prime(t)\|^2=\|AQu(t)\|^2+\|Qu^\prime(t)\|^2+\|Pg\|^2.$$

Thus reduction to the zero-kernel energy space retains the kernel velocity separately. When $K\neq\{0\}$, the displacement seminorm $\|Af\|$ alone cannot recover $Pf$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)

## Proof depends on

- [Polar decomposition of a closed densely defined operator](../../polar-decomposition-of-closed-operators.md)
- [Closed subspaces as ranges of orthogonal projections](../../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md)
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=160), AMS Graduate Studies in Mathematics 157 (2014), §5.1: the abstract wave equation (5.8), printed p. 148, and the energy of its solutions for $H=A^*A$ in Problem 5.4, pp. 149–150. The main result is derived here.
