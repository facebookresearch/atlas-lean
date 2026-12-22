# The Feller domain of the neutral Wright–Fisher generator

For the neutral Wright–Fisher diffusion without mutation ($\alpha = \theta = 0$), the generator $A$ of its Feller semigroup on $C[0, 1]$ has domain

$$D(A) = \Bigl\{ f \in C[0, 1] \cap C^2(0, 1) : x(1 - x) f''(x) \to 0 \text{ as } x \to 0^+ \text{ and as } x \to 1^- \Bigr\},$$

and $A f = \frac{1}{2} x(1 - x) f''$. The boundaries $0$ and $1$ are absorbing exit boundaries, which forces $A f = 0$ there.

## Depends on

- [Neutral Wright–Fisher diffusion semigroup](wf-semigroup.md)
- [Strongly continuous contraction semigroups, generators and cores](../../../../../Analysis/operator-theory/strongly-continuous-contraction-semigroups.md), for the definition of a Feller semigroup.
- [Generator of an operator family at a vector](../../../../../Analysis/partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/has-generator-at.md), for the norm limit defining $Af$.
- [Domain of the generator](../../../../../Analysis/partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/generator-domain.md)

## Proof depends on

- [Wright–Fisher diffusion semigroup at time zero is the identity](wf-semigroup-zero.md)
- [Semigroup law of the Wright–Fisher diffusion](wf-semigroup-add.md)
- [Contraction property of the Wright–Fisher diffusion semigroup](norm-wf-semigroup-le.md)
- [Strong continuity of the Wright–Fisher diffusion semigroup](tendsto-wf-semigroup-nhds-ge-zero.md), for continuity at time zero.
- [Wright–Fisher transition kernel represents the semigroup](integral-wf-transition-kernel.md)
- [State 0 is absorbing for the neutral transition kernel](../neutral-wright-fisher-martingale-problem/neutral-kernel-apply-zero-state.md)
- [State 1 is absorbing for the neutral transition kernel](../neutral-wright-fisher-martingale-problem/neutral-kernel-apply-one-state.md)
- [Polynomials form a core for the neutral WF semigroup](polynomials-form-a-core-for-the-neutral-wf-semig.md)
- [Generator of the Wright–Fisher diffusion on polynomials](tendsto-wf-semigroup-sub-div.md)
- [Mean value theorem for real functions](../../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)
- [Interchange of limits and derivatives at interior points](../../../../../Analysis/real-functions/differential-calculus/interchange-of-limits-and-derivatives/has-deriv-at-of-tendsto-uniformly-on-icc.md)
- [Necessity half of Hille-Yosida: generators of contraction semigroups are dissipative](../../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/necessity-half-of-hille-yosida-generators-of-con.md), for surjectivity of $\lambda I - A$ when $\lambda > 0$.
- [Extreme value theorem](../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md)
- [Nonpositive second derivatives at a local maximum](../../../../../Analysis/potential-theory/maximum-principle-for-harmonic-functions/iterated-fderiv-two-nonpos-of-is-local-m.md)

## Expansion

1. Closedness in $C[0, 1]$ of the operator $L$ on the displayed domain with $Lf(x) = \frac{1}{2} x(1 - x) f''(x)$ for $0 < x < 1$ and $Lf(0) = Lf(1) = 0$.
2. Injectivity of $\lambda I - L$ for every $\lambda > 0$.
3. Feller's classification of $0$ and $1$ as exit boundaries for zero drift and infinitesimal variance $x(1 - x)$.
4. Nonmembership of the [Kimura–Ohta mean absorption time of a neutral allele](../wright-fisher-diffusion/mean-absorption-time.md) in $D(A)$ (see [The neutral mean absorption time solves the backward equation](../wright-fisher-diffusion/generator-mean-absorption-time.md)).

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658> (one-dimensional diffusion generators).
- W. Feller, The parabolic differential equations and the associated semi-groups of transformations, *Ann. of Math.* 55 (1952), 468–519, <https://doi.org/10.2307/1969644> (generator domains and boundary conditions).
