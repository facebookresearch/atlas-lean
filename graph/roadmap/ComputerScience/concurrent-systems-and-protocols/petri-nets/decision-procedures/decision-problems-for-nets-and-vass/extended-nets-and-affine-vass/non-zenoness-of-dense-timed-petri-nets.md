# Non-zenoness of dense-timed Petri nets is undecidable

Given a dense-timed Petri net and an initial marking $M$ whose tokens have nonnegative rational ages, it is undecidable whether there is an infinite computation $\pi$ from $M$ with $\Delta(\pi)=\infty$. Here $\Delta(\pi)$ is the total delay, and delays must be separated by firings.

## Depends on

- [Dense-timed Petri nets and their computations](dense-timed-petri-nets.md)
- [Decidability by multi-stack machines](../../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Infinite runs of lossy four-counter machines from some first counter value are undecidable](infinite-runs-from-one-variable-counter.md)
- [Infinite lossy counter runs and non-zeno computations](lossy-counter-runs-and-non-zenoness.md)

## Sources

- Parosh Aziz Abdulla, Pritha Mahata and Richard Mayr, "Dense-Timed Petri Nets: Checking Zenoness, Token Liveness and Boundedness", *Logical Methods in Computer Science* 3(1:1), 2007, <https://doi.org/10.2168/LMCS-3(1:1)2007>; read in [arXiv:cs/0611048v2](https://arxiv.org/abs/cs/0611048v2), Section 6, non-zenoness problem (p. 47), Lemma 6.2 (one initial token of age zero, p. 53) and Theorem 6.3 (p. 54).
