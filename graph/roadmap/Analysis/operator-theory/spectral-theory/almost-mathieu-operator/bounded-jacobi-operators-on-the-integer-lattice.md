# Bounded Jacobi operators on the integer lattice

For bounded real sequences $a=(a_n)$ and $b=(b_n)$ indexed by $\mathbb Z$, the rule

$$
(Ju)_n=a_nu_{n+1}+a_{n-1}u_{n-1}+b_nu_n
$$

defines a bounded self-adjoint operator on all of $\ell^2(\mathbb Z;\mathbb C)$, with $\|J\|\le 2\|a\|_\infty+\|b\|_\infty$. This bound is sharp given only the two sup norms. Neither positivity of the off-diagonal weights nor periodicity is required. In particular the almost Mathieu rule, with $a_n=1$ and $b_n=2\lambda\cos(2\pi(\theta+n\alpha))$, gives a self-adjoint operator of norm at most $2+2|\lambda|$ for all real parameters.

## Depends on

- [The sequence space $\ell^2(\mathbb{Z})$](ell-two.md): the vectors are complex sequences with square-summable coordinates over the full integer lattice.
- [Bounded linear operator between normed spaces, and its operator norm](../../bounded-operators/bounded-linear-operator.md): the operator norm bounds the norm of the output on every unit vector.
- [Almost Mathieu operator](is-almost-mathieu-operator.md): this model has two unit nearest-neighbor coefficients and a bounded real cosine diagonal; irrationality plays no role in the bound.

## Proof depends on

- [Bilateral backward shift operator](../../shift-toeplitz-hankel/bilateral-shift/bilateral-backward-clm.md): write $(Bu)_n=u_{n+1}$ and let $D_c$ denote coordinate multiplication by $c$. Translation is an isometry by reindexing the sum of squares, and $\|D_cu\|_2\le\|c\|_\infty\|u\|_2$. Thus the forward-neighbor term $D_aB$ is bounded by $\|a\|_\infty$.
- [Bilateral shift operator](../../shift-toeplitz-hankel/bilateral-shift/bilateral-shift-clm.md): with $(Su)_n=u_{n-1}$ the reverse-neighbor term is $SD_a$, not $D_aS$. Hence $J=D_aB+SD_a+D_b$ on the whole space and the norm bound follows by the triangle inequality. For sharpness take constant $a_n=A\ge0$, $b_n=D\ge0$ and the normalized indicator of $\{1,\ldots,N\}$. Its inner product with its image is $D+2A(N-1)/N$, since exactly $N-1$ adjacent pairs lie inside. The limit reaches the upper bound.
- [Adjoint of a bounded operator between Hilbert spaces](../../bounded-operators/hilbert-adjoint-operator.md): the identity $B^*=S$ follows by shifting the index in the inner product (the scalar series converges absolutely by Cauchy–Schwarz). Since the weights are real, $D_a,D_b$ are self-adjoint. Thus $(D_aB)^*=SD_a$, and the two off-diagonal terms are adjoints of each other. The full-domain bounded sum equals its adjoint.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=88), AMS Graduate Studies in Mathematics 157 (2014), §2.2. Bounded self-adjointness for the two-sided Jacobi rule is posed as an exercise in Problem 2.1, printed p. 76. The quantitative norm bound, its sharpness for constant coefficients, and the almost Mathieu specialization are deductions from that rule.
