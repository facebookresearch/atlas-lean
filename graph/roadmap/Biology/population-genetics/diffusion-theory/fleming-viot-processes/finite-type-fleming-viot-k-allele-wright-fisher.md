# Finite-type Fleming–Viot and Wright–Fisher martingale problems

Let $E=\{1,\ldots,d\}$ with $d\ge1$. Let $Q=(q_{ab})$ be a finite mutation rate matrix, with nonnegative off-diagonal entries and zero row sums. In the lookdown notation, $Q=\frac\theta2(P-I)$, where $P$ is stochastic and $\theta\ge0$; conversely every finite rate matrix has such a representation, taking $\theta/2\ge\max_a(-q_{aa})$ and handling $Q=0$ separately. Identify a probability measure on $E$ with its mass vector $z\in\Delta_{d-1}$.

For $f:E^m\to\mathbb R$, put $F_f(z)=\langle f,z^{\otimes m}\rangle$. Define the finite-type Fleming–Viot polynomial operator by

$$\mathcal A F_f(z)=\sum_{r=1}^m\langle B_rf,z^{\otimes m}\rangle+\sum_{1\le r<s\le m}\langle\Phi_{rs}f-f,z^{\otimes m}\rangle,$$

where $B$ has matrix $Q$, and $\Phi_{rs}$ overwrites input $s$ with input $r$. Then this operator is well-defined on polynomial functions restricted to the simplex and equals the no-selection [multi-allele Wright–Fisher generator](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator.md):

$$L\varphi(z)=\frac12\sum_{a,b=1}^d z_a(\delta_{ab}-z_b)\,\partial_a\partial_b\varphi(z)+\sum_{b=1}^d\left(\sum_{a=1}^d z_aq_{ab}\right)\partial_b\varphi(z).$$

The measure-to-mass-vector homeomorphism gives a bijection between solution laws of the polynomial Fleming–Viot martingale problem and the Wright–Fisher martingale problem on $C^2$ test functions defined on a neighborhood of the simplex, with corresponding initial laws and the same path class on both sides (continuous, or càdlàg). This is an operator and solution-class correspondence, not a proof of existence, uniqueness, or continuity of every càdlàg solution. For $d=1$ both operators vanish on the one-point simplex.

## Cylinder indicators

For a multi-index $\mathbf n\in\mathbb N_0^d$, write $m=\sum_a n_a$ and $\varphi_{\mathbf n}(z)=\prod_a z_a^{n_a}$. Choose the cylinder indicator requiring $n_a$ sampled inputs to equal type $a$. Its mutation contribution is

$$\sum_{b:n_b\ge1} n_b\sum_a q_{ab}z_a\,\varphi_{\mathbf n-e_b}(z),$$

and its reproduction contribution is

$$\sum_{a:n_a\ge2}\binom{n_a}{2}\varphi_{\mathbf n-e_a}(z)-\binom m2\varphi_{\mathbf n}(z).$$

These are precisely the first- and second-order parts of $L\varphi_{\mathbf n}$. The restricted sums avoid undefined negative exponents, including on boundary faces. Constants ($m=0$) have generator zero.

## Parent-independent mutation and merging types

For parent-independent mutation to a probability vector $\nu$, take $p_{ab}=\nu_b$, including self draws. Then

$$\sum_a z_aq_{ab}=\frac\theta2(\nu_b-z_b).$$

For two types, with $x=z_1$, the convention is $\theta_1=\theta\nu_1$ and $\theta_2=\theta\nu_2$, giving drift $\frac12[\theta_1(1-x)-\theta_2x]$. The resampling coefficient remains $\frac12x(1-x)$.

Partition the types into nonempty classes $C_1,\ldots,C_\ell$, and define $y_A=\sum_{a\in C_A}z_a$ and $\nu'_A=\sum_{a\in C_A}\nu_a$. If $R$ is this linear aggregation map, then

$$\sum_{a\in C_A}\frac\theta2(\nu_a-z_a)=\frac\theta2(\nu'_A-y_A),\qquad \sum_{a\in C_A,b\in C_B}z_a(\delta_{ab}-z_b)=y_A(\delta_{AB}-y_B).$$

For every $C^2$ test $g$ on a neighborhood of the smaller simplex, $L_d(g\circ R)=(L_\ell g)\circ R$. Aggregation maps each parent-independent solution to a solution with target law $\nu'$ and the same $\theta$. This includes merging all types to the constant one-type process. Aggregation is a pushforward, not a bijection of solution laws.

General mutation does not permit arbitrary merging. Strong lumpability requires the rates $\sum_{b\in C_B}q_{ab}$ to be independent of the representative $a$ within each source class. No merging theorem for general mutation is asserted without that condition.

## Depends on

- [Multi-allele generator on simplex restrictions for $d\ge2$, with selection coefficients set to zero](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-wright-fisher-generator.md)
- [Parent-independent drift for $d\ge2$](../wright-fisher-diffusion-with-selection-and-mutat/k-allele-generator-with-parent-independent-mutation.md)
- [Two-allele drift and resampling coefficients](../wright-fisher-diffusion-with-mutation/mutation-generator.md)
- [Martingale problems for test–generator pairs, with initial law and path class](../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md)

## Proof depends on

- [Recovery of a finite law from its point masses](../../../../Probability/distributions/discrete/finite-distributions-as-probability-measures/to-pmf-to-measure.md) and [recovery of the masses from their law](../../../../Probability/distributions/discrete/finite-distributions-as-probability-measures/to-measure-to-pmf.md)
- [Analytic derivatives of polynomial evaluations in terms of formal partial derivatives](../../../../Analysis/approximation-theory/polynomial-approximation-with-derivatives-in-sev/has-fderiv-at-mv-polynomial-eval.md)
- [Uniform polynomial approximation through order two on a compact set in $\mathbb R^d$](../../../../Analysis/approximation-theory/polynomial-approximation-with-derivatives-in-sev/exists-mv-polynomial-near-cont-diff-on-t.md)
- [Bounded-pointwise closure of martingale tests on a countable core](../../../../Probability/markov-chains/martingale-problems/countable-bounded-pointwise-graph-core-for-marti.md)
- [Past events as preimages under the history map](../../../../Probability/stochastic-processes/filtrations/natural-filtration-as-a-pullback.md)
- [Conditional expectation characterised by integrals over past events](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/ae-eq-cond-exp-of-forall-set-integral-eq.md)

## Scope

Aggregation for general $Q$ and uniqueness for the martingale problem are separate statements. This algebraic result is a prerequisite for identifying the lookdown limit, not a consequence of it, and it restates no second multi-allele generator theorem.

## Expansion

- The mutation and reproduction identities for cylinder indicators of arbitrary multiplicities, including on boundary faces.
- Transport of the compensated martingale identities in both directions under the mass-vector homeomorphism, for continuous and càdlàg paths.
- The generator identity and pushforward of solution laws under parent-independent aggregation, and the obstruction to arbitrary merging for general $Q$.

## Sources

- M. Birkner, *Stochastic population models*, lecture notes, Johannes Gutenberg-Universität Mainz, 2025/26, <https://www.staff.uni-mainz.de/birkner/SPM2526/StochPopModels_25-26.pdf>, Sec. 1.5, (1.42)–(1.43), Remark 1.5.10, (1.47), and the monomial and derivative-approximation calculation following it. The type-merging and non-lumpability checks above are local algebraic derivations.
