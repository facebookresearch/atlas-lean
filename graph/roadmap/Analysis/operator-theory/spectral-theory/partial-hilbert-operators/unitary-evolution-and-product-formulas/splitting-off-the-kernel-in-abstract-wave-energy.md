# Splitting off the kernel in the energy of an abstract wave

On a separable complex Hilbert space $X$ let $A$ be closed and densely defined, let $H=A^*A$, and let $K=\ker A$. Write $P$ for the orthogonal projection onto $K$ and $Q=I-P$. For a classical solution of $u^{\prime\prime}+Hu=0$ with initial displacement $f\in D(H)$ and velocity $g\in D(A)$, the kernel part is

$$Pu(t)=Pf+tPg,\qquad Pu^\prime(t)=Pg.$$

The other part $Qu$ solves the wave equation for the injective nonnegative self-adjoint restriction of $H$ to $K^\perp$, with data $Qf,Qg$. The squared energy splits as

$$\|Au(t)\|^2+\|u^\prime(t)\|^2=\|AQu(t)\|^2+\|Qu^\prime(t)\|^2+\|Pg\|^2.$$

Thus reduction to the zero-kernel energy space retains the kernel velocity separately. The displacement seminorm $\|Af\|$ alone cannot recover $Pf$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md): the domain of $H$ is $\{v\in D(A):Av\in D(A^*)\}$. Classical means that $u$ is twice norm differentiable, takes values in $D(H)$ and satisfies the equation there.

## Proof depends on

- [Polar decomposition of a closed densely defined operator](../../polar-decomposition-of-closed-operators.md): $H$ is nonnegative self-adjoint, $D(H^{1/2})=D(A)$ and $\|H^{1/2}v\|=\|Av\|$. For $v\in D(H)$, $\langle v,Hv\rangle=\|Av\|^2$, while $Av=0$ implies $Av\in D(A^*)$. Thus $\ker H=K$.
- [Closed subspaces as ranges of orthogonal projections](../../../../hilbert-spaces/hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): $K$ is closed since $A$ is closed. For $v\in D(H)$, $Pv\in K\subset D(H)$ and $Hv\perp K$ by self-adjointness, hence $HQv=Hv=QHv$. The domain splits as $K\oplus (D(H)\cap K^\perp)$ and $H=0\oplus H_1$. The adjoint identity on this direct sum gives $H^*=0\oplus H_1^*$: on the first summand the representing vector is zero and on the second it is exactly the adjoint representative for $H_1$. The second domain is dense in $K^\perp$ because projecting the dense $D(H)$ gives it. Thus $H_1$ is self-adjoint and injective. Its nonnegative square root also has zero kernel by the squared-norm identity for a nonnegative self-adjoint operator. Applying the bounded projections to the wave equation gives $(Pu)^{\prime\prime}=0$ and $(Qu)^{\prime\prime}+H_1Qu=0$. Since $APu=0$ and the velocity components are orthogonal, Pythagoras gives the energy split.
- [Integral of a derivative on an ordered interval](../../../../real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md): the integrations of the kernel equation are Hilbert-valued on finite time intervals: first $Pu^\prime(t)-Pg=0$, then $Pu(t)-Pf=tPg$. Conversely, adding $Pf+tPg$ to any classical complementary solution restores the full equation and both initial data.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=162), AMS Graduate Studies in Mathematics 157 (2014), §5.1. Reduction to the injective case is posed as an exercise in Problem 5.5, printed p. 150, following the energy construction of Problem 5.4, pp. 149–150, for the abstract wave equation (5.8), p. 148. The orthogonal splitting is supplied here.
