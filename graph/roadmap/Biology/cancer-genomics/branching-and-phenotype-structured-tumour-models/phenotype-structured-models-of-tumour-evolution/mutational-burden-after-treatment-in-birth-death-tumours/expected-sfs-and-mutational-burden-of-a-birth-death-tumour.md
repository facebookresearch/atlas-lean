# Expected site frequency spectrum and mutational burden of a birth–death tumour

This overview separates the counts on a cell tree, their expectations given
survival, and the explicit expressions used to evaluate those expectations.
The linked results use constant birth and death rates within the interval
under study.

## Cell tree and population size

- The [cell labels](../part-02/cell.md), [cell noise](../part-02/cell-noise.md),
  [tree noise](../part-02/noise.md), [cell law](../part-02/cell-law.md), and
  [product noise law](../part-02/noise-law.md) specify the probability space.
  The [lifetime](../part-02/lifetime.md) uses the birth and death rates;
  [division](../part-02/divides.md) distinguishes the two events. The
  [mutation count attached to a cell](../part-02/new-mutations.md) uses the
  Poisson coordinate of its noise.
- The tree uses [birth](../part-02/is-born.md), [birth times](../part-02/birth-time.md),
  [birth by time $t$](../part-02/born-by.md), [living cells](../part-02/is-alive.md),
  and [descendants](../part-02/is-descendant.md). The [population size](../part-02/pop-size.md)
  counts living cells (zero if infinitely many). The [survival event](../part-02/survives.md)
  is that some cell is alive, and the [law given survival](../part-02/survival-law.md)
  conditions the product noise law on that event (the zero measure for a null event).
- For nonnegative rates $b,d$ with $b+d>0$, time $t\ge0$, any natural number
  $N_0$ of founders, and any mutation mean $m\ge0$, see the
  [population-size law and survival probability](pop-size-law.md)
  and the [mean population size](../part-02/integral-pop-size.md). The
  corresponding formulas are the [transition probabilities](../../../../../Probability/branching-processes/linear-birth-death-process/transition-prob.md),
  [single-founder extinction probability](../../../../../Probability/branching-processes/linear-birth-death-process/extinction-prob.md),
  [unconditioned size expression](../part-02/expected-size.md), and
  [size given survival](../../../../../Probability/branching-processes/linear-birth-death-process/conditioned-size.md).

## Counts and compound Poisson moments

- The [family size](../part-02/family-size.md) defines
  [branches of width $k$](../part-02/branches.md) and their
  [number](../part-02/branch-count.md). The
  [new-mutation frequency count](../part-02/sfs-new-count.md) sums the new
  mutations on those branches. The [living nodes](../part-02/living-nodes.md)
  here are non-founder cells born by $t$ with a living descendant, including
  themselves when alive. Their
  [number](../part-02/node-count.md) is the random count used for the
  [new-mutation burden](../part-02/burden-new-count.md).
- For $N_0\ge1$, $m,b,d,t\ge0$, $b+d>0$, and $k\ge1$ for the spectrum,
  the [spectrum moment statement](sfs-new-count-compound-poisson.md)
  and the [burden moment statement](burden-new-count-compound-poisson.md)
  give square integrability and the mean and variance identities for **new** mutations
  under the law given survival. The [general compound Poisson moments](../../../../../Probability/distributions/discrete/moments-kernels-and-identifiability-of-the-poiss/compound-poisson-moments.md)
  and [overdispersion](../../../../../Probability/distributions/discrete/moments-kernels-and-identifiability-of-the-poiss/compound-poisson-overdispersion.md) are separate results for an
  independent, square-integrable count of independent Poisson summands. Strict
  overdispersion there requires positive mutation mean and positive variance of the count.

## Expectations given survival

For the next four expectation statements, $N_0\ge1$, $m,b,d,t\ge0$, and
$b+d>0$; the two spectrum statements also require $k\ge1$.

- **Theorem 1:** the [new-mutation frequency count is integrable and has the stated expectation](integral-sfs-new-count.md)
  with the [right-hand side of Eq. (7)](../part-02/sfs-new.md). For a fixed
  finite configuration of initial mutations, the
  [preexisting-mutation frequency count is integrable and has the stated expectation](integral-sfs-pre-count.md)
  with the [right-hand side of Eq. (8)](../part-02/sfs-pre.md).
- **Theorem 2:** the [new-mutation burden is integrable and has the stated expectation](integral-burden-new-count.md)
  with the [right-hand side of Eq. (17)](../part-02/burden-new.md). For a fixed
  finite configuration of initial mutations, the
  [preexisting-mutation burden is integrable and has the stated expectation](integral-burden-pre-count.md)
  with the [right-hand side of Eq. (18)](../part-02/burden-pre.md).
  A configuration assigns each mutation its initial set of carriers; the
  [clone size](../part-02/clone-size.md), [initial spectrum](../part-02/initial-sfs.md),
  [preexisting frequency count](../part-02/sfs-pre-count.md), and
  [preexisting burden](../part-02/burden-pre-count.md) describe these counts.
- The formula identities [sum the new spectrum](has-sum-sfs-new.md)
  and [sum the preexisting spectrum](has-sum-sfs-pre.md) over
  $k\ge1$ for $b,d,t\ge0$. These are identities between the right-hand sides,
  not probabilistic assertions about the cell tree.

## Special cases and evaluations

- **Pure birth:** starting from one cell, with $d=0$, $b>0$, $m\ge0$, $t\ge0$,
  and $N\ge1$ with positive probability of size $N$ at $t$, the
  [new-mutation burden conditioned on size](burden-new-count-pure-birth-has-law.md)
  has the [Poisson law](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Probability/Distributions/Poisson/Basic.lean#L40) with mean $2m(N-1)$.
- **Balanced rates:** for $b=d>0$, $m\ge0$, $N_0\ge1$, and $t\ge0$, the
  [expectation given survival](integral-burden-new-count-balanced.md)
  uses the size *given survival*, not the unconditioned size $N_0$.
  For the formula alone, with any real $m$, $b,t\ge0$, and natural $N_0$,
  see the [integral evaluation](integral-burden-balanced.md),
  [explicit survival denominator](burden-new-balanced.md), and
  [conditioned-size form](burden-new-balanced-eq-conditioned-size.md).
  For the same $m,b,t$, the [large-$N_0$ limit](tendsto-burden-new-balanced-div.md)
  is a limit of the formula divided by $N_0$.
- **Unequal rates:** for $b\ge0$, $d>0$, $b\ne d$, and $t\ge0$, see the
  [burden integral evaluation](integral-burden-of-ne.md)
  for any real $m$ and natural $N_0$, and the
  [conditioned-size formula from one cell](burden-new-one-of-ne.md)
  for any real $m$. The [one-cell expectation given survival](integral-burden-new-count-one-of-ne.md)
  uses $m\ge0$. For $0<d<b$ and any real $m$, the
  [large-time limit from one cell](tendsto-burden-new-one-div.md)
  concerns the formula divided by the size given survival.

## Remarks

The source's claims beyond the statements above.

> “Suppose the expected initial SFS at time $t'=0$ is $E[S_{k'}^{(init)}]$, then the expected SFS of preexisting mutations conditioned on survival and fixed time $t$ is” [Eq. (8)].
>
> — Theorem 1, Eq. (8).

> “Suppose the expected initial SFS at time $t'=0$ is $E[S_{k'}^{(init)}]$, then the expected tMB of preexisting mutations conditioned on survival and time $t$ is” [Eq. (18)].
>
> — Theorem 2, Eq. (18). The linked probability statements take a fixed finite initial configuration; their right-hand-side definitions take the spectrum as an input.

> “In both expressions, the first term is due to condition on survival of the entire population and can be dropped should one be interested in the expectation including extinction.”
>
> — Discussion following Theorem 1, Eqs. (7)–(8). The linked expectations condition on survival.

> “Approximating $N_d-1\approx N_d$, we have $B^{(det)}\sim\mathrm{Poiss}(2mN_d)$, which agrees with stochastic simulations conditioned on fixed size (Fig. 3a).”
>
> — “The total mutational burden at detection,” after Eq. (19). The linked fixed-size result uses $N-1$ exactly, not this approximation.

> “For observations made on a fixed time, the varying number of cells yields an additional layer of stochasticity. Also, if $d_1>0$, there are different growth trajectories to reach size $N_d$. From equation (16), it is clear that in either of the two cases $\operatorname{Var}[B^{(det)}]>E[B^{(det)}]$ because the variance in division counts is positive, $\operatorname{Var}[R^{(det)}]>0$, implying an increased genetic heterogeneity between tumors (Fig. 3b and c).”
>
> — Same section, discussion of Fig. 3b–c and Eq. (16). The linked compound Poisson result gives the explicit hypotheses on the mutation mean and count variance; it does not assert positive count variance for every set of model parameters.

## Sources

- A. Stein and B. Werner, “On the patterns of genetic intra-tumor heterogeneity before and after treatment”, *Genetics* 230(4) (2025), iyaf101, <https://doi.org/10.1093/genetics/iyaf101>, [PMC12341898](https://pmc.ncbi.nlm.nih.gov/articles/PMC12341898/): Eqs. (1)–(2), (4)–(8), (14)–(21), Theorems 1–2, and “The total mutational burden at detection”.
