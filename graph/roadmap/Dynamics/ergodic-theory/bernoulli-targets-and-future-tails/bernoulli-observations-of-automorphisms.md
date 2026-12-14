# Which iid observations can an automorphism produce?

Let $T$ preserve a probability $\mu$ and let $p=(p_a)_{a\in A}$ be a law on a nonempty finite alphabet. Use natural logarithms and omit zero-mass letters in $H(p)=-\sum_a p_a\log p_a$. A Bernoulli observation is a measurable label whose readings at distinct times are jointly independent with law $p$. It need not tell us the whole state. A factor map must push $\mu$ to the target law and commute with the transformations almost everywhere; it need not have an inverse.

If $T$ is an ergodic automorphism of a standard probability space modulo null sets, the two-sided shift on $A^{\mathbb Z}$ with law $p^{\mathbb Z}$ is a factor of $T$ exactly when $H(p)\le h_\mu(T)$. Equality gives a factor, not necessarily an isomorphism.

## Expansion

- Establish the one-sided label criterion for an arbitrary probability-preserving transformation $T$ on $(X,\mu)$ and a law $p=(p_a)_{a\in A}$ on a nonempty finite alphabet $A$. For a measurable label $f:X\to A$, the proposed map is $x\mapsto(f(T^j x))_{j\geq0}$. State the exact finite product test for its law to be $p^{\mathbb N}$, and the converse recovery of a label from a factor onto the [one-sided shift](../mixing/shift.md), with the almost-everywhere intertwining identities on one conull set. This remains a criterion for a given label, rather than a construction from an entropy bound.
- Establish the extension from a one-sided iid observation of an automorphism modulo zero to a [two-sided observation](../mixing/two-sided-shift.md), with its uniqueness for a fixed time-zero label and the converse obtained by forgetting negative times. The coding page records only Lemma 3.3 with its aperiodicity and non-triviality hypotheses. The point-mass case and the broader one-sided criterion remain open here.
- Complete the finite-alphabet Sinai criterion for an ergodic automorphism $T$ of a standard probability space modulo null sets: the bilateral Bernoulli factor of law $p$ exists if and only if $\mathrm H(p)\leq h_\mu(T)$, where $h_\mu(T)$ denotes Kolmogorov–Sinai entropy. Record the definitions of general $G$-Bernoulli partitions and relative Rokhlin entropy used in Seward's statements, and the comparison with Kolmogorov–Sinai entropy for free $\mathbb Z$-actions. Establish that positive-entropy ergodic automorphisms are aperiodic. Account for infinite source entropy, zero source entropy, and constant labels for point laws. The source-level factor and partition pages state their own hypotheses and entropy bounds; they do not establish this full equivalence.
- Explain why the finite positive **equality** case is attained, not merely approximated in entropy. In Theorem 9.1, Claims 4–6, the perturbation estimates allow the successive Bernoulli labels with laws $p^{(k)}\to p$ of slightly smaller entropy to be chosen with summable probabilities of changing the label. They stabilise almost surely. On a fixed set of $r$ times the probability of disagreement with the limiting name is at most $r$ times the single-label error. Passing to the limit gives each exact product cylinder mass. Arbitrary unrelated factors with entropies tending to a supremum would not give this conclusion.
- Exhibit an equal-entropy factor whose systems are not isomorphic. Adjoin a uniform bit to a bilateral fair-coin shift and flip it at every step, independently of the coin path at time zero. Projection forgets the bit. Time-zero coin and phase together generate under integer translates; their length-$n$ blocks have $2^{n+1}$ equally likely values, so the added phase costs no entropy per step. The extension is ergodic: the two phase sections of an invariant set are interchanged by the shift and are invariant modulo zero under its square, which is ergodic by independence of separated cylinders. The phase prevents mixing, whereas the coin shift mixes. [Ornstein's classification](../kolmogorov-sinai-entropy/ornstein-isomorphism.md) requires that *both* systems be bilateral Bernoulli to begin with.

## Depends on

- [Bernoulli shift over a countable group](bernoulli-shift-over-a-countable-group.md)
- [Shannon entropy of a base space](shannon-entropy-of-a-base-space.md)
- [Bernoulli coding correspondence](bernoulli-coding-correspondence.md)
- [Bernoulli partitions with prescribed distribution](bernoulli-partitions-with-prescribed-distribution.md)
- [Bernoulli factors from Rokhlin entropy](bernoulli-factors-from-rokhlin-entropy.md)
- [Measurable partition modulo null sets](../kolmogorov-sinai-entropy/is-measurable-partition.md)
- [Entropy of a finite partition](../kolmogorov-sinai-entropy/partition-entropy.md)
- [Kolmogorov–Sinai entropy](../kolmogorov-sinai-entropy/ks-entropy.md)
- [The one-sided left shift](../mixing/shift.md)
- [The two-sided left shift](../mixing/two-sided-shift.md)
- [Isomorphism modulo null sets](../kolmogorov-sinai-entropy/is-isomorphic-mod0.md)
- [Ornstein's isomorphism theorem](../kolmogorov-sinai-entropy/ornstein-isomorphism.md)
- [Strong mixing](../mixing/is-mixing.md)
- [Bernoulli shifts are mixing](../mixing/is-mixing-shift.md)
- [Bernoulli shifts are ergodic](../mixing/ergodic-shift.md)

## Proof depends on

- [Finite joint laws of independent observations](../../../Probability/foundations/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md)
- [Extension from a generating π-system](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Iteration of an almost-everywhere factor identity](../kolmogorov-sinai-entropy/iterate-comp-ae-eq.md)
- [Entropy bound for a factor](../kolmogorov-sinai-entropy/ks-entropy-le-of-factor-ae.md)
- [Entropy of a Bernoulli shift](../kolmogorov-sinai-entropy/ks-entropy-bernoulli-shift.md)
- [The bilateral generator theorem](../kolmogorov-sinai-entropy/ks-entropy-eq-entropy-rel-of-is-generato.md)
- [Strong mixing](../mixing/is-mixing.md)
- [Ergodicity of positive powers](../mixing/ergodic-iterate.md)
- Seward, §9, proof of Theorem 9.1, Claims 4–6, for the equality question.

## Sources

- B. Seward, [*Positive entropy actions of countable groups factor onto Bernoulli shifts*](https://arxiv.org/pdf/1804.05269v3), 2019 preprint, pp. 1, 3–4 (classical statement, entropy comparison, Theorem 1.1), §2, p. 6 (standard spaces), §3, Lemma 3.3, pp. 10–11 (coding), and §9, Theorem 9.1 and its proof, pp. 31–35, especially Claims 5–6 for equality. The independent-partition step uses this theorem, not the computation of the entropy of a shift.
- B. Seward, *Positive entropy actions of countable groups factor onto Bernoulli shifts*, J. Amer. Math. Soc., no. 1, pp. 57–101 (refereed); [arXiv copy 1804.05269v3](https://arxiv.org/pdf/1804.05269v3), Introduction, arXiv PDF p. 1 (Sinai's factor theorem); Theorem 1.1, arXiv PDF p. 4; §2, arXiv PDF p. 8 (factor actions); §3, Lemma 3.3, arXiv PDF p. 10, and Lemmas 3.5–3.6, arXiv PDF p. 11; §9, Theorem 9.1 and its proof, arXiv PDF pp. 31–35.
- F. Paulin, [M2 course on ergodic theory and dynamical systems](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, §5.2, Proposition 5.3(8) and formula (63), pp. 129–132; Theorem 5.6, pp. 132–133; E.36(1) and its solution, pp. 139, 141. The notes state the factor theorem without proof. The bilateral conclusion here uses an invertible source; the [future-tail obstruction](invertible-observations-and-the-future-tail.md) explains why it cannot hold as printed for all endomorphisms.
