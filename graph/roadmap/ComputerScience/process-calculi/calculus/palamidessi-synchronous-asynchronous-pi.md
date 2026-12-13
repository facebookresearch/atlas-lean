# Palamidessi's theorem: no uniform encoding of the synchronous π-calculus into the asynchronous π-calculus

Mixed guarded choice strictly increases the distributed expressive power of the $\pi$-calculus: there is no uniform, parallel-preserving encoding of the full synchronous $\pi$-calculus (with mixed guarded choice) into the separate-choice $\pi$-calculus, nor into the asynchronous $\pi$-calculus $\pi_a$.

**Theorem (Palamidessi, 1997/2003).** Let $\pi$ be the synchronous $\pi$-calculus with guarded choice $\sum_i \alpha_i . P_i$ (allowing both input and output guards in the same summation, i.e., mixed choice), and let $\pi_a$ be the asynchronous $\pi$-calculus (with asynchronous outputs $\bar{x}y$ having no continuation and no output-guarded choice; more generally, the same impossibility holds for the separate-choice calculus $\pi_s$ in which no summation mixes input and output guards, since $\pi_a \subseteq \pi_s$). Call an encoding $⟦\cdot⟧ : \pi \to \pi_a$ *uniform* if:

1. (**Parallel compositionality**) $⟦P \mid Q⟧ = ⟦P⟧ \mid ⟦Q⟧$ for all processes $P, Q$;
2. (**Renaming equivariance**) $⟦\sigma(P)⟧ = \sigma(⟦P⟧)$ for every name renaming $\sigma$.

Call a semantics *reasonable* if it distinguishes two processes $P$ and $Q$ whenever in some maximal computation of $P$ the observable actions on a designated output channel $o$ differ from those of every maximal computation of $Q$. Then:

- (**Impossibility of symmetric leader election in $\pi_a$ and $\pi_s$**) No network $P = P_1 \mid \cdots \mid P_k$ ($k \ge 2$) in $\pi_a$ (or $\pi_s$) whose communication hypergraph admits a well-balanced automorphism $\sigma$ (a nontrivial automorphism whose orbits all have equal size $\ge 2$) with $P$ symmetric under $\sigma$ can solve leader election.
- (**Existence in $\pi$**) Every connected hypergraph admits a symmetric electoral system in the synchronous $\pi$-calculus $\pi$.
- (**Non-encodability**) Consequently, there exists no uniform encoding of $\pi$ into $\pi_a$ (nor into $\pi_s$) preserving a reasonable semantics.

## Depends on

- [Processes of the π-calculus](the-calculus-syntax-substitution-structural-cong/proc.md)
- [Reduction relation of the π-calculus](the-calculus-syntax-substitution-structural-cong/step.md)
- [Structural congruence of π-calculus processes](the-calculus-syntax-substitution-structural-cong/cong.md)
- [Strong barbed bisimilarity](strong-free-channel-barbed-bisimilarity/barbed-bisimilar.md)

## Proof depends on

None.

## Expansion

Add planned definition pages for the synchronous $\pi$-calculus with mixed guarded choice, the asynchronous / separate-choice fragments $\pi_a \subseteq \pi_s$, process communication hypergraphs $H(P)$, well-balanced hypergraph automorphisms, symmetric electoral systems, uniform encodings, and reasonable semantics (following Palamidessi, 1997/2003, Sections 2–6). Prove: (1) the confluence / symmetry-preservation lemma (Section 4, Lemma 4.1 / Theorem 4.2): in $\pi_a$ (and $\pi_s$, Section 7), any computation of a network symmetric under a well-balanced automorphism $\sigma$ can be extended to a symmetric maximal computation that never breaks symmetry, hence cannot elect a unique leader; (2) the constructive leader-election protocol in $\pi$ using mixed guarded choice and private name extrusion on any connected hypergraph (Section 5, Theorem 5.1); and (3) since any uniform encoding preserves symmetry and any reasonable semantics distinguishes electoral from non-electoral systems, no uniform reasonable encoding $\pi \to \pi_a$ (or $\pi \to \pi_s$) exists (Section 6, Remark 6.1).

## Sources

- C. Palamidessi, "Comparing the expressive power of the synchronous and asynchronous π-calculi", *Mathematical Structures in Computer Science* 13(5) (2003), 685–719 (conference version: *POPL 1997*, 256–265; Sections 4–7: Theorems 4.2, 5.1, Remark 6.1).
