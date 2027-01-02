# Zero-entropy observations and the Pinsker factor

Let $T$ preserve a probability $\mu$. Work in the measure algebra: two measurable events differing on a null set give the same observation. For an event $A$, write $a(A)$ for the partition into $A$ and its complement, ignoring null atoms. The Pinsker algebra collects the events for which repeated yes/no observations generate zero entropy per step. It describes a factor without requiring a point-set quotient.

## Depends on

- [KS entropy](../../kolmogorov-sinai-entropy/ks-entropy.md)
- [Bilateral shift](../../mixing/two-sided-shift.md)
- [Partition of a space by an event and its complement](partition-by-an-event.md)
- [Pinsker algebra of a measure-preserving map](pinsker-algebra.md)

## Proof depends on

- [The Pinsker algebra is a σ-algebra invariant under the map](pinsker-algebra-is-an-invariant-sigma-algebra.md)
- [The Pinsker algebra defines a factor through the identity map](pinsker-factor-is-a-factor.md)
- [The Pinsker factor has zero entropy](pinsker-factor-has-zero-entropy.md)
- [Semi-conjugacies onto zero-entropy systems are measurable for the Pinsker algebra](semi-conjugacies-onto-zero-entropy-systems.md)
- [Information, rate comparison and exhaustion](../information-in-orbit-names.md)
- [Entropy rate under an a.e. factor map](../../kolmogorov-sinai-entropy/entropy-rel-preimage-of-ae.md)
- [Entropy of a finite label given a σ-algebra](../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/quantized-conditional-entropy.md), multiplied by $\ln 2$ to use nats
- [Tail zero-one law](../../../../Probability/foundations/independence-and-zero-one-laws/kolmogorov-s-zero-one-law/measure-zero-or-one-of-measurable-set-li.md)
- [Conditional expectations along a decreasing filtration](../../../../Probability/martingales/backwards-martingales-and-l-vy-s-downward-theore/levy-downward-ae.md)
- [Preimages under nonsingular maps preserve equality almost everywhere](../../nonsingular-transformations/nonsingular-preimages-preserve-ae-equality.md), for item 1.

## Expansion

The pages listed first under `## Proof depends on` settle the statement for the Pinsker algebra of measurable sets of $(X, \mathcal{B})$, $\Pi(T) = \{B \in \mathcal{B} : h_\mu(T, \{B, {}^cB\}) = 0\}$: it is a σ-algebra invariant under $T$, the identity map makes $(X, \Pi(T), \mu|_{\Pi(T)}, T)$ a factor, this factor has zero entropy, and every measured semi-conjugacy onto a system of zero entropy is measurable for $\Pi(T)$ (F. Paulin's course notes, preliminary 2026–27 version, exercise E.39, p. 140, with its solution, pp. 142–143). A good expansion adds, from sources that prove them:

1. The statement in the measure algebra, as the node puts it. No source read works in the measure algebra or states that $h_\mu(T, \{A, {}^cA\})$ depends only on the class of $A$ modulo null sets, so that $\Pi(T)$ is a union of such classes and its classes form a sub-σ-algebra of the measure algebra. Paulin states that the entropy and the conditional entropy of partitions are unchanged by equality modulo $0$ ((60), p. 122) and that pullback preserves equality modulo $0$ (p. 121), but not the corresponding statement for $h_\mu(T, \cdot)$. No page defines the measure algebra.
2. Triviality of the Pinsker algebra as positive entropy relative to every finite partition with at least two sets of positive measure. No source read states this equivalence. Paulin's exercise E.40 (p. 140) calls the second property completely positive entropy; M. Hochman's *Notes on ergodic theory* (2017) give Definition 11.6.1, "CPE (K) systems" (p. 102), as a heading without text.
3. K-systems and the bilateral iid shift. Paulin's exercise E.40 (p. 140) defines K-systems and asks to show that Bernoulli systems are K-systems and that K-systems have completely positive entropy; the notes print no solution, and the Paris-Saclay TD 4 sheet does not treat it. Lead: O. Sarig, *Lecture Notes on Ergodic Theory* (April 3, 2023), Definition 3.8 and Proposition 3.5 with its proof, pp. 96–97, which define K automorphisms and prove that every invertible Bernoulli scheme has the K property. No source read proves that the Pinsker algebra of a K-system is trivial: Hochman's Theorem 11.6.3 (p. 102) relates completely positive entropy to uniform mixing, but his notes leave completely positive entropy undefined.

## Sources

- F. Paulin, [M2 course in ergodic theory and dynamical systems](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), 2026–27, Proposition 5.3 and E.39–40, pp. 128–129, 140, 142–143 (the worked solution is for E.39).
- M. Hochman, [*Notes on ergodic theory*](https://math.huji.ac.il/~mhochman/courses/ergodic-theory-2017/notes.pdf), July 2017, §§11.4–11.6, pp. 99–103, especially the entropy comparison with a remote tail.
- Université Paris-Saclay, [M2 ergodic theory, TD 4](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/TD4_TheoErg2024.pdf), 2024–25, exercise 2, p. 1.
