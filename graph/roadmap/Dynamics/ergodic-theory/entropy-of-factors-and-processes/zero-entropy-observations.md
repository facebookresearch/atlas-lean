# Zero-entropy observations and the Pinsker factor

Let $T$ preserve a probability $\mu$. Work in the measure algebra: two measurable events differing on a null set give the same observation. For an event $A$, write $a(A)$ for the partition into $A$ and its complement, ignoring null atoms. The Pinsker algebra collects the events for which repeated yes/no observations generate zero entropy per step. It describes a factor without requiring a point-set quotient.

## Expansion

- Define $\Pi_T$ by $h_\mu(T,a(A))=0$. Complementation preserves this condition; finite unions preserve it because their binary partitions are coarser than the join of the two tests, whose rate is at most the sum of the rates. For partial unions $U_n\uparrow U$, the test for $U$ differs from the test for $U_n$ with probability $\epsilon_n\to0$. Knowing the old answer and the disagreement bit determines the new answer, so $H(a(U)\mid a(U_n))\le H_{\rm bin}(\epsilon_n)\to0$. The conditional-entropy bound on the rate then puts $U$ in $\Pi_T$.
- Show that the resulting subalgebra is the maximal zero-entropy factor. Shifting a block one time step preserves its law, so $T^{-1}\Pi_T\subseteq\Pi_T$. The identity gives a factor on this smaller measurable structure. Every finite partition there is a join of zero-rate binary tests, so the factor has zero entropy. For maximality, under a measure-preserving a.e. factor map to any zero-entropy system, each target event pulls back to a binary test of the same rate. Thus its inverse-image algebra lies in $\Pi_T$. In particular, triviality of $\Pi_T$ is equivalent to positive rate for every finite partition with at least two positive-mass atoms.
- For an automorphism, a K-filtration can be specified by a completed σ-algebra $\mathcal C$ with $T^{-1}\mathcal C\subseteq\mathcal C$, trivial intersection of its successive pullbacks modulo zero, and translates $T^m\mathcal C$ ($m\ge0$) generating the whole algebra modulo zero. The bilateral iid shift on a finite alphabet has such an algebra: use coordinates at times $j\ge0$ and the independent tail zero-one law.
- Show that this filtration forces $\Pi_T$ to be trivial. For a finite partition $B$ measurable in some $\mathcal F=T^m\mathcal C$, its observations at times $n,2n,\ldots$ are measurable in $T^{-n}\mathcal F$. Thus $h(T^n,B)\ge H(B\mid T^{-n}\mathcal F)\to H(B)$ by downward martingale convergence on atom indicators and continuity of finite entropy. Approximate any finite $P$ by such a $B$ in partition distance: the rate comparison is uniform in $n$, giving $h(T^n,P)\to H(P)$. A zero-rate $P$ has $h(T^n,P)\le n h(T,P)=0$ by deleting the intermediate observations, hence is trivial.

## Depends on

- [KS entropy](../kolmogorov-sinai-entropy/ks-entropy.md)
- [Bilateral shift](../mixing/two-sided-shift.md)

## Proof depends on

- [Information, rate comparison and exhaustion](information-in-orbit-names.md)
- [Entropy rate under an a.e. factor map](../kolmogorov-sinai-entropy/entropy-rel-preimage-of-ae.md)
- [Entropy of a finite label given a σ-algebra](../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/quantized-conditional-entropy.md), multiplied by $\ln 2$ to use nats
- [Tail zero-one law](../../../Probability/foundations/kolmogorov-s-zero-one-law/measure-zero-or-one-of-measurable-set-li.md)
- [Conditional expectations along a decreasing filtration](../../../Probability/martingales/backwards-martingales-and-l-vy-s-downward-theore/levy-downward-ae.md)

## Sources

- F. Paulin, [M2 course in ergodic theory and dynamical systems](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, Proposition 5.3 and E.39–40, pp. 128–129, 140, 142–143 (the worked solution is for E.39).
- M. Hochman, [*Notes on ergodic theory*](https://math.huji.ac.il/~mhochman/courses/ergodic-theory-2017/notes.pdf), July 2017, §§11.4–11.6, pp. 99–103, especially the entropy comparison with a remote tail.
- Université Paris-Saclay, [M2 ergodic theory, TD 4](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD4_TheoErg2024.pdf), 2024–25, exercise 2, p. 1.
