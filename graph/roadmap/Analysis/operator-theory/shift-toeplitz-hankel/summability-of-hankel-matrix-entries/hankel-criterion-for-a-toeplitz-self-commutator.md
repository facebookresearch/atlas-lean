# A Hankel trace criterion for an analytic Toeplitz self-commutator

Let $a=(a_k)_{k\ge0}$ be an absolutely summable complex sequence, extended by zero at negative indices. On $\ell^2(\mathbb N_0)$ form the lower triangular Toeplitz matrix $T_{ij}=a_{i-j}$ and the shifted Hankel matrix $H_{ij}=a_{i+j+1}$. Then

$$
C=T^*T-TT^*=HH^*\ge0.
$$

For $f(z)=\sum_{k\ge0}a_kz^k$ on the unit disk $\mathbb D$, the positive operator $C$ has extended trace

$$
\operatorname{Tr}_+(C)=\sum_{k\ge1}k|a_k|^2=\frac1\pi\int_{\mathbb D}|f'(z)|^2\,dA(z),
$$

where $dA$ is ordinary planar area and infinity is allowed. Thus $C$ is trace class exactly when this Dirichlet integral is finite, or equivalently when $H$ is Hilbert–Schmidt. Absolute summability of $a$ alone does not guarantee finite trace: let $a_{2^m}=m^{-2}$ for $m\ge1$ and all other coefficients vanish.

## Depends on

- [Toeplitz operator with absolutely summable symbol](../toeplitz-operators/toeplitz-operator.md): the zero extension defines a bounded Toeplitz operator by an absolutely convergent sum of diagonal slices.
- [Hankel operator with absolutely summable symbol](../hankel-operators/hankel-operator.md): the shifted symbol $k\mapsto a_{k+1}$ is absolutely summable too, so its anti-diagonal slices give a bounded Hankel operator.

## Proof depends on

- [Toeplitz operator applied to a standard basis vector](../toeplitz-operators/toeplitz-operator-apply-single.md): fix $i\ge j$. The $(i,j)$ entry of $T^*T$ is $\sum_{l\ge0}a_{l+i-j}\overline{a_l}$ and that of $TT^*$ is the same sum restricted to $0\le l\le j$. Both formulas follow by multiplication on standard basis vectors; the first sum converges absolutely by Cauchy–Schwarz.
- [Matrix entries of the Hankel operator](../hankel-operators/hankel-operator-apply.md): the difference is $\sum_{u\ge0}a_{i+1+u}\overline{a_{j+1+u}}=(HH^*)_{ij}$. Self-adjointness supplies the entries for $i<j$. Equality on all matrix entries gives the bounded-operator identity, hence positivity.
- [Trace-class operators on an arbitrary Hilbert space](../../spectral-theory/trace-class-and-traces/trace-class-operators.md): for the positive operator $C$ the extended trace is the sum of its nonnegative diagonal entries. Reindexing gives $\sum_{i,u\ge0}|a_{i+u+1}|^2=\sum_{k\ge1}k|a_k|^2$, since exactly $k$ pairs contribute index $k$. This sum of squared entries is also the Hilbert–Schmidt test for $H$. In the sparse example the trace terms $2^m/m^4$ do not even tend to zero, although $\sum_m m^{-2}$ converges.
- [Hilbert–Schmidt matrix](../../compact-and-fredholm/hilbert-schmidt-operators/is-hilbert-schmidt.md): the same double sum tests exactly whether $H$ is Hilbert–Schmidt.
- [Rescaled Bergman monomials are orthonormal](../../../complex-analysis/analytic-function-spaces/bergman-space/orthonormal-bergman-monomial.md): to identify this squared matrix sum with the area integral, first integrate on the disk of radius $0<R<1$. The differentiated power series converges uniformly there. Angular orthogonality followed by radial integration gives $\pi^{-1}\int_{|z|<R}|f^\prime(z)|^2\,dA=\sum_{k\ge1}k|a_k|^2R^{2k}$. Let $R\uparrow1$ on both sides by monotone convergence.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=181), AMS Graduate Studies in Mathematics 157 (2014), §6.3, Problem 6.14 (first bullet), printed p. 169: the Hilbert–Schmidt test for Hankel entries is posed as an exercise in this problem. Lemma 6.15, (6.28), pp. 167–168, computes the trace of a trace-class operator from an orthonormal basis. The shifted Hankel factorization for the Toeplitz self-commutator, the disk integral and the example are deductions, not conclusions attributed to the exercise.
