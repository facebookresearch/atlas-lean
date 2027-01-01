# The neutral K-allele Wright–Fisher semigroup on the simplex by multinomial duality

Let $K \ge 2$ and let $\Delta$ be the simplex of allele frequencies. Fix $\theta \ge 0$ and a probability vector $\nu$ on the $K$ types. In one neutral generation with $M$ gene copies, where $M$ is a positive integer with $M \ge \theta/2$, each copy keeps its parental type with probability $1 - \theta/(2M)$ and redraws it from $\nu$ with probability $\theta/(2M)$. The next generation is a multinomial sample of size $M$ from the resulting type frequencies. Write $W_M$ for this one-generation operator with parent-independent mutation, including no mutation when $\theta = 0$.

For each $t \ge 0$ and each integer $n \ge 0$, the powers $W_M^{\lfloor tM \rfloor}$ preserve the space of polynomials of degree at most $n$, act triangularly by total degree and converge on this space as $M \to \infty$. For every $f \in C(\Delta)$, $W_M^{\lfloor tM \rfloor}f$ converges uniformly on $\Delta$ to $T_t f$, where $(T_t)_{t \ge 0}$ is a Feller semigroup whose generator acts on polynomials as the neutral $K$-allele generator with the specified mutation.

## Depends on

- [Generator of the K-allele Wright–Fisher diffusion with mutation and genic selection](../../wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator.md)
- [The K-allele generator with parent-independent mutation](../../wright-fisher-diffusion-with-selection-and-mutat/k-allele-generator-with-parent-independent-mutation.md)
- [Multinomial distribution](../../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial.md)
- [Strongly continuous contraction semigroups, generators and cores](../../../../../Analysis/operator-theory/strongly-continuous-contraction-semigroups.md), for the definitions of a Feller semigroup and its generator.

## Proof depends on

- [Multinomial mass formula on the simplex](../../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial-real-eq-factorial-div.md)
- [Nonnegativity of the multinomial mass function](../../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/multinomial-real-nonneg.md)
- [Normalization of the multinomial distribution](../../../../../Probability/distributions/discrete/multinomial-laws-and-agreement-coupled-labellings/multinomial-distribution/sum-multinomial-real.md)
- [Powers of a positive endomorphism are positive](pow-nonneg.md)
- [Powers of a unital endomorphism fix the constant function](pow-apply-one.md)
- [For x ≥ 0, the floor of x/c times c tends to x as c tends to 0⁺](../../../../coalescent-theory/multiple-merger-coalescents/kingman-limit-of-cannings-models/tendsto-floor-div-mul.md), for the limit of $\lfloor tM \rfloor/M$.
- [Compound-interest limit in a Banach algebra](../../../../../Analysis/operator-algebras/banach-algebras-and-functional-calculus/exponential-limits-and-the-lie-trotter-formula/tendsto-one-add-inv-smul-pow.md), for the exponential limit of rescaled powers.
- [For a bounded linear operator $A$ on a Banach space, the family $(e^{tA})_{t\in\mathbb{R}}$ is a one-parameter uniformly continuous group](../../../../../Analysis/operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/exponential-of-a-bounded-operator-is-a-uniformly-continuous-group.md)
- [The generator of an exponential semigroup](../../../../../Analysis/partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/has-generator-at-exp.md)
- [Is Compact simplex](../../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/is-compact-simplex.md)
- [Point-separating subalgebras are dense](../../../../../Topology/function-spaces/stone-weierstrass-theorem/point-separating-subalgebras-are-dense.md), for uniform density of polynomial restrictions.
- [Cauchy property of uniform contractions extends from a dense set](cauchy-seq-apply-of-dense.md)
- [Limits of uniform contractions extend from a dense set](tendsto-apply-of-dense.md)
- [Lumping cells of a multinomial sample](../../../../../Probability/hypothesis-testing/exact-binomial-tests-and-the-clopper-pearson-int/conditional-binomial-tests/measure-real-lumped-counts-eq-multinomia.md), for the counts of one type and its complement.
- [Neutral Wright–Fisher diffusion semigroup](wf-semigroup.md)
- [The Feller semigroup of the Wright–Fisher diffusion with mutation](mutation-wf-feller-semigroup-via-polynomial-dual.md), for the two-allele limit with mutation.

## Expansion

1. The mixed monomial formula for $W_M$ and its triangularity by total degree, including degrees above $M$.
2. Operator-norm convergence of $M(W_M-I)$ to the neutral $K$-allele generator on each space of polynomial restrictions of degree at most $n$.
3. Compatibility of the polynomial limits across degrees and the Feller property of their extension to $C(\Delta)$.
4. Consistency of each coordinate projection $x \mapsto x_i$ with the two-allele semigroup: neutral without mutation, and with scaled mutation parameters $\theta\nu_i$ towards type $i$ and $\theta(1-\nu_i)$ away from it otherwise.

## Sources

- S. N. Ethier, A class of degenerate diffusion processes occurring in population genetics, *Comm. Pure Appl. Math.* 29 (1976), 483–493, <https://doi.org/10.1002/cpa.3160290503> (degenerate diffusions).
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Chapter 10, Section 2.
