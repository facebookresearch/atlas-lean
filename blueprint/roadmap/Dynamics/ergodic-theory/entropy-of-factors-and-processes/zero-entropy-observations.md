# Zero-entropy observations and the Pinsker factor

Let $T$ preserve a probability $\mu$. Work in the measure algebra: two measurable events differing on a null set give the same observation. For an event $A$, write $a(A)$ for the partition into $A$ and its complement, ignoring null atoms. The Pinsker algebra collects the events for which repeated yes/no observations generate zero entropy per step. It describes a factor without requiring a point-set quotient.

## Expansion

- Define $\Pi_T$ by $h_\mu(T,a(A))=0$. Complementation preserves this condition; finite unions preserve it because their binary partitions are coarser than the join of the two tests, whose rate is at most the sum of the rates.
- Prove countable closure: for partial unions $U_n\uparrow U$, the test for $U$ differs from the test for $U_n$ with probability $\epsilon_n\to0$. Knowing the old answer and the disagreement bit determines the new answer, so $H(a(U)\mid a(U_n))\le H_{\rm bin}(\epsilon_n)\to0$. The conditional-entropy bound on the rate then puts $U$ in $\Pi_T$.
- Show $T^{-1}\Pi_T\subseteq\Pi_T$: shifting a block one time step leaves its law unchanged. The identity map to the space with this smaller measurable structure is a factor; every finite partition there is a join of zero-rate binary tests, so its KS entropy is zero.
- Prove maximality modulo null sets: under a measure-preserving a.e. factor map to any zero-entropy system, each target event pulls back to a binary test of the same rate. Thus its inverse-image algebra lies in $\Pi_T$. In particular, triviality of $\Pi_T$ is equivalent to positive rate for every finite partition with at least two positive-mass atoms.

## Depends on

- [KS entropy as a supremum over finite observations](../kolmogorov-sinai-entropy/ks-entropy.md)

## Proof depends on

- [Entropy rate of a pulled-back observation](../kolmogorov-sinai-entropy/entropy-rel-preimage-of-ae.md)

## Sources

- F. Paulin, [M2 course in ergodic theory and dynamical systems](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, Proposition 5.3 and Exercise E.39 with its solution, pp. 140, 142–143.
