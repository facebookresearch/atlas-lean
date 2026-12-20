# Positive operators from relative variance readings

Let $T$ be a bounded positive **injective** operator on a nonzero complex Hilbert space. For a labeled positive trace-class state $\rho$ of trace one the only reading is the dimensionless number

$$R_T(\rho)=\frac{\operatorname{tr}(\rho T^2)}{\operatorname{tr}(\rho T)^2}.$$

It is one plus the variance divided by the square of the mean. Neither individual moment is measured. Fix any one known reference state $\sigma$; it need not be faithful. For each unit vector $x$ write $P_x$ for its rank-one projection and measure the four states $(1-t)\sigma+tP_x$ at $t=0,1/3,2/3,1$. The reading at zero is shared by all probes.

These measurements determine exactly $T/\operatorname{tr}(\sigma T)$. No positive lower spectral bound is needed for identification. All positive multiples of $T$ give the same readings, even if every state is measured. In complex dimension $d$, it suffices to use the $d^2$ pure probes $e_j$, $(e_j+e_k)/\sqrt2$ and $(e_j+ie_k)/\sqrt2$ for $j<k$, where $(e_j)$ is any orthonormal basis, and their two reference mixtures each, at most $1+3d^2$ readings in all.

**Stability.** Suppose $T,S$ are boundedly invertible and each has condition number at most $K\ge1$, i.e. its maximum spectral value divided by its minimum spectral value is at most $K$. Let

$$\epsilon=\sup_{x,\ t\in\{0,1/3,2/3,1\}}\left|R_T((1-t)\sigma+tP_x)-R_S((1-t)\sigma+tP_x)\right|,$$

the supremum over the four weights and **all** unit vectors $x$. Then

$$\left\|\frac{T}{\operatorname{tr}(\sigma T)}-\frac{S}{\operatorname{tr}(\sigma S)}\right\|\le [54(K+1)K^4]^{1/3}\,\epsilon^{1/3}.$$

The constant is independent of dimension; no commutativity of $T$ and $S$ is assumed. The exponent, not the displayed prefactor, is sharp for every $K>1$, even with all mixed states available and in dimension two. The bound using all unit vectors is distinct from the finite exact-recovery statement.

**Scalar inversion.** For each $x$, call the two endpoint readings $b=R_T(\sigma)$ and $a=R_T(P_x)$, and the interior readings $y_t$. Find the common **positive** root $z$ of the two equations

$$ y_t(1-t+tz)^2=(1-t)b+ta z^2,\qquad t=1/3,2/3.$$

For actual data there is exactly one: it is the unknown mean ratio $z=\langle x,Tx\rangle/\operatorname{tr}(\sigma T)$. Solve either quadratic (allowing a linear equation) and keep the positive root satisfying the other. Neither equation is identically zero because the coefficient of the linear power of $z$ on the left is positive. No choice of eigenbasis of the unknown operator or differentiation of measured data is required.

## Depends on

- [The trace-class ideal and its basis-independent cyclic trace](../../operator-theory/spectral-theory/trace-class-and-traces/trace-class-ideal-and-cyclic-trace.md)

## Proof depends on

- [Variance as second moment minus squared mean](../../operator-theory/bounded-operators/robertson-schr-dinger-uncertainty-relation/variance-eq.md)
- [Numerical radius of a self-adjoint operator](../../operator-theory/spectral-theory/numerical-range-and-numerical-radius/numerical-radius-eq-norm-of-is-self-adjo.md)
- [Spectral theorem for compact normal operators](../../operator-theory/spectral-theory/compact-normal-hilbert-basis.md)
- [The norm of a self-adjoint element of a unital C\*-algebra equals its spectral radius](../../operator-algebras/banach-algebras-and-functional-calculus/spectra-of-elements-in-c-algebras/cstar-hermitian-norm-spectral-radius.md)
- [The spectrum lies in the conjugate of the closed numerical range](../../operator-theory/spectral-theory/numerical-range-and-numerical-radius/spectrum-subset-star-image-closure-numer.md)

## Expansion

A good expansion links these prerequisites:

- Complex polarization: the quadratic form of a bounded operator on a complex Hilbert space determines its sesquilinear form (Teschl, §2.2, (2.16)–(2.17), printed p. 67) (no page yet).
- The expectation of a bounded operator in a positive trace-class state of trace one is the weighted average of its expectations at the unit eigenvectors of the state (no page yet).
- On unit vectors, the quadratic form of a bounded self-adjoint operator lies between the least and greatest points of its spectrum (no page yet).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=76), AMS Graduate Studies in Mathematics 157 (2014), §2.1, (2.5)–(2.6), printed p. 64, for expectation and variance in a pure state; §2.2, (2.16)–(2.17), printed p. 67, for quadratic forms.

The main result is derived here.
