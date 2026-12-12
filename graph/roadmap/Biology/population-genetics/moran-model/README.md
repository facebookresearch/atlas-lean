# Moran model

- [Up-step probability of the Moran process](moran-up.md)
- [Down-step probability of the Moran process](moran-down.md)
- [Fixation probability of the Moran process](moran-fixation.md)
- [One-step transition probabilities of the Moran process](moran-prob.md)
- [No up-step from the fixed state of the Moran process](moran-up-last.md)
- [No down-step from the empty state of the Moran process](moran-down-zero.md)
- [Moran up-step probability is r times the down-step probability](mul-moran-down.md)
- [Nonnegativity of the Moran up-step probability](moran-up-nonneg.md)
- [Nonnegativity of the Moran down-step probability](moran-down-nonneg.md)
- [Moran up- and down-step probabilities sum to at most one](moran-up-add-moran-down-le-one.md)
- [One-step expectation under the Moran process](sum-moran-prob-mul.md)
- [Moran process as a stochastic matrix](moran-matrix.md)
- [An absent mutant is never fixed](moran-fixation-zero.md)
- [A fixed mutant stays fixed](moran-fixation-self.md)
- [First-step equation of the Moran fixation probability](moran-fixation-eq-first-step.md)
- [Uniqueness of the fixation probability](eq-moran-fixation.md)
- [Lower bound on the Moran fixation probability of an advantageous mutant](one-sub-inv-pow-le-moran-fixation.md)
- [Upper bound on the Moran fixation probability of a disadvantageous mutant](moran-fixation-le-pow.md)
- [Fixation probability of the chain](tendsto-mat-pow-moran-matrix-last.md)
- [Loss probability of the chain](tendsto-mat-pow-moran-matrix-zero.md)
- [Closed form of Kimura's fixation probability](kimura-fixation-half.md)
- [Diffusion limit of the Moran fixation probability](tendsto-moran-fixation-diffusion.md)
- [Fixation probability from a set of mutants](fixation-prob-from.md)
- [The fixation probability of a single mutant depends only on its environment](fixation-prob-from-singleton.md)
- [The fixation probability of a uniformly placed mutant](fixation-prob-eq-average.md)
- [Fixation probabilities with homogeneous rates](fixation-prob-from-eq-moran-fixation.md)
- [Neutrality with homogeneous rates](is-neutral-iff-of-homogeneous.md)

- [Minimum fixation probability of the Moran process on graphs](minimum-fixation-probability-of-the-moran-process.md)
- [The suppressor graphs $H_{a,k}$ of Goldberg, Lapinskas and Richerby](goldberg-lapinskas-richerby-suppressor-graphs.md)
- [The weighted potential does not increase in expectation on the suppressor graphs](weighted-potential-on-the-suppressor-graphs.md)
- [Fixation probability at most $10r^2/\sqrt n$ on the suppressor graphs](fixation-on-the-suppressor-graphs.md)
- [Worst-case absorption time of the Moran process on graphs](worst-case-absorption-time-on-graphs.md)

- [Fixation probability in a frequency-dependent Moran process](frequency-dependent-moran-fixation-product-formu.md)
- [The one-third rule for weak selection in the Moran process](one-third-rule-under-weak-selection.md)
- [Weak-selection fixation probabilities in structured populations](weak-selection-fixation-probabilities/README.md)
- [Neutral Moran genealogy as a relabeled Cannings model](moran-model-genealogy-per-step-c-2-n-2-and-time.md)

- [Moran and Cannings models: generator limits and effective size](moran-and-cannings-models-generator-limits-and-e.md)
- [Punctuated evolution in the weak-mutation limit](punctuated-evolution-in-the-weak-mutation-limit/README.md)
- [Copy number dynamics of genetic elements](copy-number-dynamics-of-genetic-elements/README.md)
- [Moran models with heterogeneous resampling rates](moran-models-with-heterogeneous-resampling-rates/README.md)
- [Stein's method approximations in population genetics](stein-method-approximations-in-population-genetics/README.md)
- [Moran process in heterogeneous environments](moran-process-in-heterogeneous-environments/README.md)
- [Algebraic dualities of Wright–Fisher and Moran models](algebraic-dualities-of-wright-fisher-and-moran-models/README.md)
- [Common ancestor type process](common-ancestor-type-process/README.md)
- [Entropy rates of evolutionary Markov chains](entropy-rates-of-evolutionary-markov-chains/README.md)
- [Infinitely many genes model with horizontal transfer](infinitely-many-genes-model-with-horizontal-transfer/README.md)
- [Labelled Moran model with selection](labelled-moran-model-with-selection/README.md)
- [Colonization time of the Moran process on graphs](colonization-time-of-the-moran-process-on-graphs.md)
- [Age extremes in Moran models](age-extremes-in-moran-models/README.md)
- [Moran process fixation times](moran-process-fixation-times/README.md)
- [Poissonian interacting trajectories of clonal interference](poissonian-interacting-trajectories-of-clonal-interference/README.md)
- [Voter model and coalescing random walks](voter-model-and-coalescing-random-walks/README.md)
- [Isothermal theorem for every initial set of mutants](isothermal-theorem-for-evolutionary-graphs.md)

## Neutral sampling on the pair-coalescence clock

In a neutral population of $N\ge 1$ individuals, what is the chance that a
sample taken without replacement at time $t\ge 0$ contains only mutants?
The forward calculation tracks mutants in the whole
population. The backward calculation tracks just the number of ancestors
of the sample. The two answers agree at finite $N$. The unit rate belongs
to an **unordered** pair of lineages: giving each direction rate one instead
of one half doubles both generators.

- [The pair clock for neutral Moran replacements](neutral-moran-pair-clock.md)
- [Mutant count generator on the Moran pair clock](neutral-moran-count-generator.md)
- [Ancestral counts on the Moran pair clock](neutral-moran-ancestry.md)
- [The all-mutant sampling matrix](moran-sampling-matrix.md)
- [Generator identity for Moran sampling](moran-sampling-generator-identity.md)
- [Finite neutral Moran sampling duality](neutral-moran-sampling-duality.md)
- [Neutral Moran frequency is a martingale](neutral-moran-frequency-martingale.md)
- [Error from sampling mutants with replacement](moran-sampling-error.md)
- [Fixed-time Moran moments in the Wright–Fisher limit](neutral-moran-moment-limit.md)

R. Alkemper and M. Hutzenthaler, [*Graphical Representation of Some Duality Relations in Stochastic Population Models*](https://arxiv.org/abs/0706.3852v1), Electronic Communications in Probability 12 (2007), 206–220, §1, pp. 3–4 and §3, (3.6)–(3.8), give the clock rates and sampling identities. Their reference [3] is P. Donnelly, [*The transient behaviour of the Moran model in population genetics*](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/transient-behaviour-of-the-moran-model-in-population-genetics/573BFE7D41AF721F5D3EAA93A7A3AB94), Mathematical Proceedings of the Cambridge Philosophical Society 95 (1984), 349–358 (not read; unverified).
