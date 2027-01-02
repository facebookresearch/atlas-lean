# The one-sided Bernoulli factor criterion

Let $T:X\to X$ be an ergodic, measurable, probability-preserving endomorphism of a standard probability space $(X,\mathcal B,\mu)$, that is, a standard Borel probability space modulo null sets, with completion allowed. No inverse or finite generator is assumed. Let $p=(p_a)_{a\in A}$ be a probability law on a nonempty finite discrete alphabet $A$. Use natural logarithms for both entropies.

There exists a measurable label $f:X\to A$ for which the map

$$
x\longmapsto (f(T^j x))_{j\ge 0}
$$

has law $p^{\mathbb N}$ if and only if

$$
H(p)=-\sum_{a:p_a>0}p_a\log p_a\ \le\ h_\mu(T).
$$

Equivalently the one-sided left shift on $A^{\mathbb N}$ with its product σ-algebra and law $p^{\mathbb N}$ is a factor: the factor map pushes $\mu$ to that law and intertwines almost everywhere. The criterion includes finite positive equality. Infinite source entropy permits every finite law; zero source entropy permits exactly point masses.

## Expansion

- Equivalence between one-sided Bernoulli factors and measurable labels with iid forward readings.
- The entropy bound for an iid observation.
- A compact metric model modulo null sets with a Borel endomorphism.
- Existence of an iid label of law $p$ when $H(p)<h_\mu(T)$, including infinite source entropy.
- Existence of an iid label at equal entropy, including the point-mass case.

## Depends on

- [Ergodicity](../ergodic-transformations/invariant-sets-modulo-null-sets.md) and [measure preservation](../ergodic-theorems-and-averages/measure-preserving-transformations/transporting-a-measure-exactly.md)
- [Isomorphism modulo null sets](../kolmogorov-sinai-entropy/is-isomorphic-mod0.md)
- [Kolmogorov–Sinai entropy](../kolmogorov-sinai-entropy/ks-entropy.md) and [finite entropy in nats](../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/shannon-entropy-mul-log-two.md)
- [The one-sided shift](../mixing/shift.md) and [the product σ-algebra](../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)

## Proof depends on

- [Iteration of an almost-everywhere intertwining](../kolmogorov-sinai-entropy/iterate-comp-ae-eq.md) and [Dynkin's π–λ theorem](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Entropy under factors](../kolmogorov-sinai-entropy/ks-entropy-le-of-factor-ae.md), [the shift entropy lower bound](../kolmogorov-sinai-entropy/of-real-le-ks-entropy-shift.md) and [invariance under isomorphism modulo null sets](../kolmogorov-sinai-entropy/ks-entropy-eq-of-is-isomorphic-mod0.md)
- [The finite-name entropy limit](../entropy-of-factors-and-processes/pinsker-factor/entropy-of-finite-partitions/existence-of-the-entropy-relative-to-a-partition.md) and [monotonicity under refinement](../entropy-of-factors-and-processes/pinsker-factor/entropy-of-finite-partitions/monotonicity-of-the-entropy-relative-to-a-partition.md)
- [The entropy chain rule](../entropy-of-factors-and-processes/pinsker-factor/entropy-of-finite-partitions/chain-rule-for-conditional-entropy.md), [conditioning on finer information](../entropy-of-factors-and-processes/pinsker-factor/entropy-of-finite-partitions/conditioning-on-a-finer-partition.md) and [the alphabet size bound](../../../InformationTheory/entropy-and-mutual-information/finite-information-measures-agreement-with-mathl/shannon-entropy-le-logb-card.md)
- [The ergodic theorem for time averages](../ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md) and [ergodicity of an iid shift](../mixing/ergodic-shift.md)
- [Summable probabilities and almost-sure stabilisation](../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Maximal coupling](../../../Probability/convergence-of-measures/distances-between-probability-measures/total-variation-and-couplings-on-finite-spaces/exists-maximal-coupling.md) and [Pinsker's inequality for finite laws](../../../InformationTheory/information-inequalities/total-variation-and-pinsker-s-inequality/csiszar-kullback-pinsker-of-support.md)

## Sources

The label criterion for standard probability spaces, including completions, is derived here. The commit message gives an independent proof.

- M. Wu, [*A proof of Furstenberg’s conjecture on the intersections of ×p and ×q-invariant sets*](https://arxiv.org/pdf/1609.08053v3), 2019 preprint, §§2.2, 2.4.1–2.4.2, pp. 8–10, and Theorem 6.3, p. 24. Wu states the unilateral factor theorem and refers to Ornstein and Weiss for its proof. The finite generator used in Wu’s Theorem 6.1 is not a hypothesis of Theorem 6.3.
