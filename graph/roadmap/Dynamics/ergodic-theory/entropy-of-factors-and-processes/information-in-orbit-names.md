# Information in successive observations

Read a finite measurable partition $P$ as a random label, discarding null atoms and allowing relabelling. All logarithms below are natural: multiply the entropy in bits of the finite label law by $\ln 2$ before comparing it with a dynamical entropy. A conditional entropy for a pair of labels measures one observation; an entropy rate measures a long orbit name.

## Expansion

- On a positive-mass atom $C\cap D$ of $P\vee Q$, the information about $P$ after observing $Q$ is $-\ln(\mu(C\cap D)/\mu(D))$. Averaging gives $H(P\mid Q)$. Independence is equivalent both to agreement a.e. with $-\ln\mu(C)$ and to $H(P\mid Q)=H(P)$: the gap is the average relative entropy of the conditional label law from its marginal.
- Show that $d(P,Q)=H(P\mid Q)+H(Q\mid P)$ is a metric on unlabelled partitions modulo null sets. Zero conditional entropy means each positive atom of the conditioning partition determines the other label. The chain rule gives the triangle inequality and, for a probability-preserving $T$, the block bound $h(T,P)-h(T,Q)\le H(P\mid Q)$ by conditioning each time coordinate separately.
- Establish entropy exhaustion: if the coarsenings of a family of partitions are dense for $d$, their refiners' rates have supremum $h(T)$. In particular one can approximate any fixed finite partition by one with atoms in a generating Boolean algebra: approximate each label set in measure and resolve overlaps, then use continuity of the finite joint entropy at the diagonal law.
- For stationary $P$-names, $H(P\mid\bigvee_{j=1}^n T^{-j}P)$ decreases to $h(T,P)$: the block entropy is a sum of these successive increments, with first term $H(P)$. If $T$ is invertible and the nonnegative-time names already generate modulo zero, the strictly positive-time names generate too. Conditional expectations of the atom indicators then recover the indicators, so the limiting increment and hence the system entropy are zero. This last conclusion does not hold for a merely bilateral generator.

- For ergodic $T$ and finite $P$, let $C_n(x)$ be the atom containing $x$ in its first $n$ observations. Prove the finite-partition Shannon–McMillan–Breiman theorem: $-n^{-1}\ln\mu(C_n(x))\to h(T,P)$ almost surely and in $L^1$. Factor each word mass into conditional label probabilities given longer and longer future windows. Their information functions converge by martingale convergence on atom indicators; the supremum has an integrable tail (on the first window where information exceeds $u$, sum the conditional probabilities below $e^{-u}$, for each label). The triangular averages can then be compared with the Birkhoff averages of the limit using the integrable tail suprema of the differences.

## Depends on

- [Kolmogorov–Sinai entropy](../kolmogorov-sinai-entropy/ks-entropy.md)
- [Finite partition entropy](../kolmogorov-sinai-entropy/partition-entropy.md)
- [Entropy relative to a partition](../kolmogorov-sinai-entropy/entropy-rel.md)
- [Conditional entropy of two labels](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/finite-conditional-entropy.md)

## Proof depends on

- [Entropy chain rule for a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/shannon-entropy-eq-add-finite-conditiona.md)
- [Conversion of bits to nats](../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/shannon-entropy-mul-log-two.md)
- [Equality in Gibbs’ inequality](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/cross-entropy-eq-shannon-entropy-iff.md)
- [Time averages of an integrable observation](../ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)
- [Increasing information and conditional expectation](../../../Probability/martingales/levy-s-upward-theorem/levy-upward-theorem.md)
- [One-sided generator theorem](../kolmogorov-sinai-entropy/ks-entropy-eq-entropy-rel-of-is-strong-g.md)

## Sources

- F. Paulin, [M2 course in ergodic theory and dynamical systems](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, §§5.1–5.2, Propositions 5.1, 5.3, 5.7; E.31–32, E.37 and their indications, pp. 138–142.
- M. Hochman, [*Notes on ergodic theory*](https://math.huji.ac.il/~mhochman/courses/ergodic-theory-2017/notes.pdf), July 2017, §§10.4–10.5, pp. 87–91, especially Theorem 10.5.1 and its proof (log loss, expressed here in nats).
- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §§9.1–9.4, in particular Lemma 9.13 and Proposition 9.14, pp. 84–91.
