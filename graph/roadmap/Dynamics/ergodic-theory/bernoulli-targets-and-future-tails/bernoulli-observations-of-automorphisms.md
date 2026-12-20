# Which iid observations can an automorphism produce?

Let $T$ preserve a probability $\mu$ and let $p=(p_a)_{a\in A}$ be a law on a nonempty finite alphabet. Use natural logarithms and omit zero-mass letters in $H(p)=-\sum_a p_a\log p_a$. A Bernoulli observation is a measurable label whose readings at distinct times are jointly independent with law $p$. It need not tell us the whole state. A factor map must push $\mu$ to the target law and commute with the transformations almost everywhere; it need not have an inverse.

If $T$ is an ergodic automorphism of a standard probability space modulo null sets, the two-sided shift on $A^{\mathbb Z}$ with law $p^{\mathbb Z}$ is a factor of $T$ exactly when $H(p)\le h_\mu(T)$. Equality gives a factor, not necessarily an isomorphism.

## Expansion

- Prove that for a probability-preserving transformation $T$ of $(X,\mu)$, a law $p=(p_a)_{a\in A}$ on a nonempty finite alphabet $A$ and a [measurable](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) $f:X\to A$, the map $x\mapsto(f(T^jx))_{j\geq0}$ pushes $\mu$ to $p^{\mathbb N}$ if and only if $\mu\{x:f(T^{j_i}x)=a_i\text{ for }i\leq r\}=\prod_{i\leq r}p_{a_i}$ for all distinct $j_1,\ldots,j_r\geq0$ and $a_1,\ldots,a_r\in A$, and that every factor map onto the one-sided shift with law $p^{\mathbb N}$ agrees [almost everywhere](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md) with the map built from its time-zero coordinate (not covered in Seward, *Positive entropy actions of countable groups factor onto Bernoulli shifts*, 2019, or in Paulin, *M2 course on ergodic theory and dynamical systems*, 2026).
- Prove that for an automorphism $T$ modulo null sets and a label $f$ whose one-sided map has law $p^{\mathbb N}$, the map $x\mapsto(f(T^jx))_{j\in\mathbb Z}$ is a factor map onto the two-sided shift with law $p^{\mathbb Z}$, and that it is the unique such factor map, almost everywhere, with time-zero coordinate $f$ (not covered in Seward, *Positive entropy actions of countable groups factor onto Bernoulli shifts*, 2019, or in Paulin, *M2 course on ergodic theory and dynamical systems*, 2026).
- Prove that an ergodic automorphism with positive Kolmogorov–Sinai entropy is aperiodic (not covered in Seward, *Positive entropy actions of countable groups factor onto Bernoulli shifts*, 2019, or in Paulin, *M2 course on ergodic theory and dynamical systems*, 2026).
- Define the Rokhlin entropy of a probability-measure-preserving action $G\curvearrowright(X,\mu)$ as $h_G(X,\mu)=\inf\{\mathrm H(\alpha\mid\mathcal I_G):\alpha$ a countable Borel partition of $X$ with $\mathcal B(X)\subseteq\sigma\text{-alg}_G(\alpha)\vee\mathcal I_G\}$, where $\mathcal I_G$ is the $\sigma$-algebra of $G$-invariant Borel sets, $\sigma\text{-alg}_G(\alpha)$ is the smallest $G$-invariant $\sigma$-algebra containing $\alpha$ and $\mathrm H(\cdot\mid\cdot)$ is conditional Shannon entropy (Seward, 2019, §2).
- Prove that the Rokhlin entropy of an aperiodic ergodic automorphism equals its Kolmogorov–Sinai entropy (Seward, 2019, Introduction, citing Alpeev and Seward, Corollary 7.2).
- Prove that an ergodic automorphism with zero Kolmogorov–Sinai entropy has a bilateral Bernoulli factor of law $p$ exactly when $p$ is a point mass (not covered in Seward, *Positive entropy actions of countable groups factor onto Bernoulli shifts*, 2019, or in Paulin, *M2 course on ergodic theory and dynamical systems*, 2026).
- Prove that adjoining to the bilateral fair-coin shift a uniform phase bit that flips at every step gives an ergodic system of the same entropy that factors onto the fair-coin shift and is not isomorphic to it (not covered in Seward, *Positive entropy actions of countable groups factor onto Bernoulli shifts*, 2019, or in Paulin, *M2 course on ergodic theory and dynamical systems*, 2026).

## Depends on

- [Finite observations modulo null sets](../kolmogorov-sinai-entropy/is-measurable-partition.md)
- [Kolmogorov–Sinai entropy](../kolmogorov-sinai-entropy/ks-entropy.md)
- [One-sided shift](../mixing/shift.md) and [two-sided shift](../mixing/two-sided-shift.md)
- [Isomorphism modulo zero](../kolmogorov-sinai-entropy/is-isomorphic-mod0.md)

## Proof depends on

- [Finite joint laws of independent observations](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md) and [extension from a generating π-system](../../../MeasureTheory/measurable-spaces/pi-systems-and-the-theorem/dynkin-s-pi-lambda-theorem/induction-on-inter.md)
- [Iteration of an almost-everywhere factor identity](../kolmogorov-sinai-entropy/iterate-comp-ae-eq.md)
- [Entropy bound for a factor](../kolmogorov-sinai-entropy/ks-entropy-le-of-factor-ae.md), [finite iid shift entropy](../kolmogorov-sinai-entropy/ks-entropy-bernoulli-shift.md) and the [bilateral generator theorem](../kolmogorov-sinai-entropy/ks-entropy-eq-entropy-rel-of-is-generato.md)
- [Mixing](../mixing/is-mixing.md) and [ergodicity of its positive powers](../mixing/ergodic-iterate.md)
- [Bernoulli coding correspondence](bernoulli-coding-correspondence.md)
- [Bernoulli partitions with prescribed distribution](bernoulli-partitions-with-prescribed-distribution.md)

## Sources

- B. Seward, [*Positive entropy actions of countable groups factor onto Bernoulli shifts*](https://arxiv.org/pdf/1804.05269v3), 2019 preprint, pp. 1, 3–4 (classical statement, entropy comparison, Theorem 1.1), §2, p. 6 (standard spaces), §3, Lemma 3.3, pp. 10–11 (coding), and §9, Theorem 9.1 and its proof, pp. 31–35, especially Claims 5–6 for equality. The independent-partition step uses this theorem, not the computation of the entropy of a shift.
- F. Paulin, [M2 course on ergodic theory and dynamical systems](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, §5.2, Proposition 5.3(8) and formula (63), pp. 129–132; Theorem 5.6, pp. 132–133; E.36(1) and its solution, pp. 139, 141. The notes state the factor theorem without proof. The bilateral conclusion here uses an invertible source; the [future-tail obstruction](invertible-observations-and-the-future-tail.md) explains why it cannot hold as printed for all endomorphisms.
- B. Seward, *Positive entropy actions of countable groups factor onto Bernoulli shifts*, J. Amer. Math. Soc., no. 1, pp. 57–101; [arXiv copy 1804.05269v3](https://arxiv.org/pdf/1804.05269v3), Introduction, arXiv PDF p. 1; §3, Lemma 3.3, arXiv PDF p. 10; §9, Theorem 9.1 and its proof, arXiv PDF pp. 31–35.
