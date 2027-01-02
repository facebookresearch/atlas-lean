# Identification of limits of measure-valued processes as Fleming–Viot solutions

Let $E$ be a compact metric space and $B$ a bounded jump-type mutation operator on $C(E)$, and let $\mu^N$ be $\mathcal M_1(E)$-valued Markov processes with generators $A_N$. Suppose that

- $\sup_\mu |A_N \Phi_f(\mu) - A \Phi_f(\mu)| \to 0$ for every polynomial test function $\Phi_f$, as for the [Moran approximation of the Fleming–Viot generator](finite-type-moran-approximation-of-the-fleming-v.md), where $A$ is the Fleming–Viot generator;
- the laws of the $\mu^N$ are [C-tight](tightness-of-measure-valued-approximations-in-c.md) on $D([0, T], \mathcal M_1(E))$;
- the initial laws converge weakly to $\mu_0$.

Then every subsequential limit in law of $(\mu^N)$ has continuous paths and solves the Fleming–Viot martingale problem for $(A, \mu_0)$ on polynomial test functions. The graph of $A$ on polynomials has a countable core: the rational linear span of the pairs $(\Phi_f, A\Phi_f)$ with $f$ in a countable dense subset of each $C(E^n)$ is dense in the bounded-pointwise sense, since $\Phi_{f_k} \to \Phi_f$ and $A \Phi_{f_k} \to A \Phi_f$ uniformly when $f_k \to f$ uniformly. For finite $E$ this is the identification of limits of $K$-allele processes as the $K$-allele Wright–Fisher diffusion.

## Depends on

- [Finite-type / Moran approximation of the Fleming-Viot generator](finite-type-moran-approximation-of-the-fleming-v.md)
- [Tightness of measure-valued approximations in C([0,T], M1(E))](tightness-of-measure-valued-approximations-in-c.md)
- [Strongly continuous contraction semigroups, generators and cores](../../../../Analysis/operator-theory/strongly-continuous-contraction-semigroups.md)
- [Bounded-rate jump Markov process on a compact space by uniformization](../../../../Probability/markov-chains/markov-processes-from-transition-semigroups/bounded-rate-jump-markov-process-on-a-compact-sp.md)
- [Fleming–Viot martingale-problem solutions satisfy the moment hierarchy](fleming-viot-martingale-problem-solutions-satisf.md)
- [Martingale problems](../../../../Probability/markov-chains/martingale-problems/martingale-problems-generic-definition.md)
- [Probability measures on a Polish space form a Polish space](../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/probability-measures-on-a-polish-space-form-a-polish-space.md)
- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](../../../../Probability/convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)
- [C-tightness: tight laws with vanishing maximal jumps have continuous limit points](../../../../Probability/convergence-of-measures/skorokhod-space/c-tightness-criterion.md)
- [Finite-type Fleming–Viot and Wright–Fisher martingale problems](finite-type-fleming-viot-k-allele-wright-fisher.md)

## Proof depends on

- [Existence by approximation: limits of chains solve the limit martingale problem](../../../../Probability/markov-chains/martingale-problems/existence-by-approximation-limits-of-chains-solv.md)
- [Countable bounded-pointwise graph core for martingale problems](../../../../Probability/markov-chains/martingale-problems/countable-bounded-pointwise-graph-core-for-marti.md)
- [Point-separating subalgebras are dense](../../../../Topology/function-spaces/stone-weierstrass-theorem/point-separating-subalgebras-are-dense.md)
- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../../../../Probability/convergence-of-measures/prokhorov-theorem-on-a-polish-space.md)
- [Feller processes solve the martingale problem of their generator](../../../../Probability/markov-chains/martingale-problems/feller-markov-processes-solve-their-martingale-p.md)
- [Martingale-problem limits on a locally compact state space](../../../../Probability/markov-chains/martingale-problems/martingale-problem-limits-on-a-locally-compact-s.md)
- [D([0,T],E) is Polish for Polish E](../../../../Probability/convergence-of-measures/skorokhod-space/d-0-t-e-is-polish-for-polish-e.md)
- [Continuous mapping theorem on a Polish space](../../../../Probability/convergence-of-measures/continuous-mapping-on-polish-and-outer-approxima/tendsto-map-of-tendsto-of-ae-continuous-2.md)
- [Pointwise limits of measurable functions are measurable](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable-of-tendsto-metrizable.md)
- [Fubini's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/integral-integral-swap.md)
- [Bounded convergence theorem](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/bounded-convergence-theorem/tendsto-integral-of-bounded-convergence.md)
- [Dynkin's π–λ theorem](../../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Uniqueness in law for the K-allele martingale problem with a general bounded mutation matrix](../construction-and-markov-properties-of-wright-fisher/neutral-wright-fisher-martingale-problem/uniqueness-in-law-for-the-k-allele-martingale-pr.md)
- [Borel sigma-algebra of D equals the coordinate sigma-algebra; fdd determine laws](../../../../Probability/convergence-of-measures/skorokhod-space/borel-sigma-algebra-of-d-equals-the-coordinate-s.md)

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley, 1986, Chapter 4 (identification of limits), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>
