# Bounded Jacobi operators on the integer lattice

For bounded real sequences $a=(a_n)$ and $b=(b_n)$ indexed by $\mathbb Z$, the rule

$$
(Ju)_n=a_nu_{n+1}+a_{n-1}u_{n-1}+b_nu_n
$$

defines a bounded self-adjoint operator on all of $\ell^2(\mathbb Z;\mathbb C)$. Neither positivity of the off-diagonal weights nor periodicity is required.

## Depends on

- [The sequence space $\ell^2(\mathbb{Z})$](ell-two.md): the vectors are complex sequences with square-summable coordinates over the full integer lattice.
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md): the operator norm bounds the norm of the output on every unit vector.
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): self-adjoint means that $J$ equals its adjoint.

## Proof depends on

- [Bilateral backward shift operator](../../shift-toeplitz-hankel/bilateral-shift/bilateral-backward-clm.md): write $(Bu)_n=u_{n+1}$ and let $D_c$ denote coordinate multiplication by $c$. Translation is an isometry by reindexing the sum of squares, and $\|D_cu\|_2\le\|c\|_\infty\|u\|_2$. Thus the forward-neighbor term $D_aB$ is bounded by $\|a\|_\infty$.
- [Bilateral shift operator](../../shift-toeplitz-hankel/bilateral-shift/bilateral-shift-clm.md): with $(Su)_n=u_{n-1}$ the reverse-neighbor term is $SD_a$, not $D_aS$. Hence $J=D_aB+SD_a+D_b$ on the whole space, and it is bounded by the triangle inequality.
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md): the identity $B^*=S$ follows by shifting the index in the inner product (the scalar series converges absolutely by Cauchy–Schwarz). Since the weights are real, $D_a,D_b$ are self-adjoint. Thus $(D_aB)^*=SD_a$, and the two off-diagonal terms are adjoints of each other. The full-domain bounded sum equals its adjoint.

## Related topics

- [Almost Mathieu operator](is-almost-mathieu-operator.md): the special case of unit off-diagonal weights and a bounded real cosine diagonal.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=88), AMS Graduate Studies in Mathematics 157 (2014), §2.2. Bounded self-adjointness for the two-sided Jacobi rule is posed as an exercise in Problem 2.1, printed p. 76.
