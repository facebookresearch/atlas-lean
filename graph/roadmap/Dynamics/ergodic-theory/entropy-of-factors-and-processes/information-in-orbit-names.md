# Information in successive observations

Read a finite measurable partition $P$ as a random label, discarding null atoms and allowing relabelling. Throughout, $T$ is a probability-preserving measurable self-map of a probability space. All logarithms below are natural: multiply the entropy in bits of the finite label law by $\ln 2$ before comparing it with a dynamical entropy. A conditional entropy for a pair of labels measures one observation; an entropy rate measures a long orbit name.

## Expansion

- Show that $\int_X I_{P\mid Q}\,d\mu=H(P\mid Q)$, where $H(P\mid Q)$ is the conditional entropy of the $P$-atom label given the $Q$-atom label, converted to nats. Show that independence of $P$ and $Q$ is equivalent both to $I_{P\mid Q}(x)=-\ln\mu(C)$ almost everywhere on the $P$-atom $C$ and to $H(P\mid Q)=H(P)$. Express $H(P)-H(P\mid Q)$ as the average, over the $Q$-labels, of the relative entropy of the conditional $P$-label law from its marginal.
- Show that $H(P\mid Q)=0$ precisely when each positive-measure $Q$-atom determines the $P$-label almost everywhere. Use this and the chain rule to prove that $d(P,Q)=H(P\mid Q)+H(Q\mid P)$ is a metric after identifying partitions up to relabelling and null sets. Apply [Rokhlin’s inequality](rokhlin-entropy-rate-inequality.md) in both directions to conclude that $|h(T,P)-h(T,Q)|\le d(P,Q)$.
- Prove that if the coarsenings of a family of finite partitions are dense for $d$, the supremum of the rates of the family members is $h(T)$. For a Boolean algebra that generates the measurable sets, approximate the label sets of any fixed finite partition in measure, resolve overlaps and fill the remainder to obtain a partition in the algebra, and use continuity of finite joint entropy at the diagonal label law to get convergence in $d$.
- If $T$ is invertible and the names at times $j\ge 0$ generate modulo null sets, show by pulling back this generating sigma-algebra that the names at times $j\ge 1$ also generate. Use convergence of the conditional expectations of the $P$-atom indicators to those indicators to show that $H(P\mid\bigvee_{j=1}^n T^{-j}P)$ tends to zero. By the [future-window limit](entropy-rate-from-future-windows.md) this gives $h(T,P)=0$; use the generator theorem to conclude $h(T)=0$. A merely bilateral generator need not give zero entropy.
- For ergodic $T$ and finite $P$, let $C_n(x)$ be the atom of the first $n$ observations containing $x$. Prove $-n^{-1}\ln\mu(C_n(x))\to h(T,P)$ almost surely and in $L^1$. Factor each word probability into conditional label probabilities given successively longer future windows. Use martingale convergence of the conditional expectations of atom indicators to obtain convergence of the corresponding information functions. Bound the tail of their supremum by considering, for each label, the first window on which its conditional probability falls below $e^{-u}$ and summing the probability of that label over these first-crossing events. Use integrable suprema of the differences over late windows to compare the triangular averages with the Birkhoff averages of the limiting information function.

## Depends on


- [Kolmogorov–Sinai entropy](../kolmogorov-sinai-entropy/ks-entropy.md)
- [Finite partition entropy](../kolmogorov-sinai-entropy/partition-entropy.md)
- [Entropy relative to a partition](../kolmogorov-sinai-entropy/entropy-rel.md)
- [Conditional entropy of two labels](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/finite-conditional-entropy.md)
- [Conditional information of finite partitions](conditional-information-of-partitions.md)

## Proof depends on


- [Entropy chain rule for a finite joint law](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/shannon-entropy-eq-add-finite-conditiona.md)
- [Conversion of bits to nats](../../../InformationTheory/entropy-and-mutual-information/conditional-mutual-information/shannon-entropy-mul-log-two.md)
- [Equality in Gibbs’ inequality](../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/cross-entropy-eq-shannon-entropy-iff.md)
- [Time averages of an integrable observation](../ergodic-theorems-and-averages/birkhoff-ergodic-theorem/birkhoff-pointwise-ergodic.md)
- [Increasing information and conditional expectation](../../../Probability/martingales/levy-s-upward-theorem/levy-upward-theorem.md)
- [One-sided generator theorem](../kolmogorov-sinai-entropy/ks-entropy-eq-entropy-rel-of-is-strong-g.md)
- [Finer conditioning lowers partition entropy](conditioning-on-a-finer-partition.md)
- [Rokhlin’s entropy-rate inequality](rokhlin-entropy-rate-inequality.md)
- [Entropy rate from finite future windows](entropy-rate-from-future-windows.md)

## Sources

- F. Paulin, [M2 course in ergodic theory and dynamical systems](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, §§5.1–5.2, Propositions 5.1, 5.3, 5.7; E.31–32, E.37 and their indications, pp. 138–142.
- M. Hochman, [*Notes on ergodic theory*](https://math.huji.ac.il/~mhochman/courses/ergodic-theory-2017/notes.pdf), July 2017, §§10.4–10.5, pp. 87–91, especially Theorem 10.5.1 and its proof (log loss, expressed here in nats).
- Y. Benoist and F. Paulin, [*Systèmes dynamiques élémentaires*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_sysdyn.pdf), §§9.1–9.4, in particular Lemma 9.13 and Proposition 9.14, pp. 84–91.
