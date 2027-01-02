# The Feller semigroup of the Wright–Fisher diffusion with mutation

Let $\theta_1, \theta_2 \ge 0$ and $\theta = \theta_1 + \theta_2$, with no selection. Then:

1. $\mathcal{L}_{0, \theta}$ maps the polynomials of degree at most $n$ into themselves, for every $n$;
2. the rescaled powers of the Bernstein-type operator of one Wright–Fisher generation with mutation converge on polynomials and on all of $C[0, 1]$ to a positive, unital, strongly continuous contraction semigroup $P^{\theta}_t$;
3. the generator of $P^{\theta}_t$ acts on polynomials as $\mathcal{L}_{0, \theta}$.

## Depends on

- [Generator of the Wright–Fisher diffusion with selection and mutation](../../wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator.md), for $\alpha = 0$
- [Martingale problem for the Wright–Fisher diffusion with selection and two-way mutation](../../wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md), for the time and mutation scaling
- [Allele frequency after one generation of two-way mutation](../../wright-fisher-diffusion-with-mutation/mutated-freq.md)
- [One generation of the neutral Wright–Fisher chain](wf-step.md), for the Bernstein operator $W_M$
- [Strongly continuous contraction semigroups, generators and cores](../../../../../Analysis/operator-theory/strongly-continuous-contraction-semigroups.md), for the definitions of a Feller semigroup and its generator

## Proof depends on

- [Kimura operators with affine drift are twice the mutation generator](affine-drift-one-dimensional-kimura-operator-on.md), for triangularity with $b(x) = \theta_1 - \theta x$
- [One Wright–Fisher generation acting on monomials](wf-step-x-pow.md)
- [One Wright–Fisher generation is a sup-norm contraction](norm-wf-step-le.md)
- [One Wright–Fisher generation fixes constants](wf-step-apply-one.md)
- [One Wright–Fisher generation preserves nonnegativity](wf-step-nonneg.md)
- [Powers of a unital endomorphism fix the constant function](pow-apply-one.md)
- [Powers of a positive endomorphism are positive](pow-nonneg.md)
- [Uniform generator convergence of the Wright–Fisher chain with selection and mutation](../../wright-fisher-diffusion-with-mutation/uniform-generator-convergence-with-selection-and.md)
- [Compound-interest limit in a Banach algebra](../../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/tendsto-one-add-inv-smul-pow.md)
- [The exponential product law](../../../../../LinearAlgebra/determinants-and-matrix-identities/commuting-matrix-exponentials/exponential-product-law.md)
- [Derivative of the exponential curve in a Banach algebra](../../../../../Analysis/ordinary-differential-equations/one-parameter-groups-of-matrices/derivative-of-the-exponential-curve-in-a-banach-algebra.md)
- [Weierstrass approximation theorem on the unit interval](dense-polynomial-functions.md)
- [Cauchy property of uniform contractions extends from a dense set](cauchy-seq-apply-of-dense.md)
- [Limits of uniform contractions extend from a dense set](tendsto-apply-of-dense.md)
- [Diffusion approximation of the Wright–Fisher transition operators](tendsto-wf-step-pow-floor.md), for the neutral limit

## Expansion

For $M > \max(\theta_1,\theta_2)/2$ gene copies, write $B_M f = (W_M f) \circ p_M$, where $p_M(x) = (1-u_2)x + u_1(1-x)$ and $u_i = \theta_i/(2M)$. Let $V_n$ be the space of polynomials of degree at most $n$ with the sup norm on $[0,1]$, and $A_n$ the restriction of $\mathcal L_{0,\theta}$ to $V_n$.

1. Positivity, preservation of constants, contractivity and invariance of every $V_n$ for $B_M$.
2. Operator-norm convergence on each $V_n$ of $M(B_M-I)$ to $A_n$ and of $B_M^{\lfloor tM\rfloor}$ to $\exp(tA_n)$ as $M\to\infty$, for each $t\ge 0$.
3. Compatibility of the polynomial limits across degrees and their unique extension to a Feller semigroup on $C[0,1]$.
4. Agreement with the neutral Wright–Fisher semigroup for $\theta=0$ and the first-moment identity $P^{\theta}_t x = \theta_1/\theta + (x - \theta_1/\theta)\, e^{-\theta t/2}$ for $\theta>0$.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Chapter 10, Sections 1 and 2.
- S. N. Ethier, A class of degenerate diffusion processes occurring in population genetics, *Comm. Pure Appl. Math.* 29 (1976), 483–493, <https://doi.org/10.1002/cpa.3160290503> (degenerate diffusions in population genetics).
