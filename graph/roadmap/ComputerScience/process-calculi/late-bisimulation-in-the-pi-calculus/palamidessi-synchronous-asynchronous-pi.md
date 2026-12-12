# Palamidessi's theorem: no uniform encoding of synchronous into asynchronous π-calculus

Mixed guarded summation (synchronizing input and output choices) strictly increases the expressive power of the $\pi$-calculus: there is no uniform, reasonable encoding of the full synchronous $\pi$-calculus into the asynchronous $\pi$-calculus.

**Theorem (Palamidessi, 2003).** Let $\pi$ denote the synchronous $\pi$-calculus with mixed guarded choice ($\alpha_1.P_1 + \alpha_2.P_2$) and let $\pi_a$ denote the asynchronous $\pi$-calculus (no output prefix continuation and no output-guarded choice, or no mixed choice). Then there exists no *uniform* and *reasonable* encoding $⟦ - ⟧ : \pi \to \pi_a$—that is, no translation that:

1. is homomorphic with respect to parallel composition ($⟦ P \mid Q ⟧ = ⟦ P ⟧ \mid ⟦ Q ⟧$);
2. commutes with bijective channel renamings ($⟦ \sigma(P) ⟧ = \sigma(⟦ P ⟧)$);
3. preserves observable success / convergence (a reasonable semantics preserving barbs and diverging/converging behavior across symmetric networks).

In particular, symmetric leader election on an arbitrary symmetric network (such as a ring of prime size $n \ge 3$, or a symmetric clique) is solvable in $\pi$ with mixed choice, whereas no symmetric network in $\pi_a$ can solve leader election with guaranteed termination.

## Depends on

- [Late transition semantics of the π-calculus](late-transition-semantics-of-the-pi-calculus.md)
- [Strong bisimulations up to restriction are contained in strong late bisimilarity](strong-bisimulations-up-to-restriction.md)

## Proof depends on

- [Late transition semantics of the π-calculus](late-transition-semantics-of-the-pi-calculus.md)
- [Strong bisimulations up to restriction are contained in strong late bisimilarity](strong-bisimulations-up-to-restriction.md)

## Expansion

Formalize the synchronous $\pi$-calculus with mixed choice, the asynchronous $\pi$-calculus $\pi_a$, network automorphisms (channel-renaming symmetries), symmetric leader election networks, and uniform reasonable encodings. Prove: (1) the Confluence / Symmetry Preservation Lemma for $\pi_a$: in any symmetric network $P = P_0 \mid \cdots \mid P_{k-1}$ in $\pi_a$, because output emissions are non-blocking and choices cannot synchronize across output and input guards simultaneously, every computation step can be completed into a symmetric round preserving the automorphism $\sigma$ (yielding an infinite symmetric execution in which no unique leader is ever elected); (2) an explicit symmetric leader-election protocol in $\pi$ using mixed guarded choice; and (3) since any uniform encoding preserves network symmetry, no uniform reasonable encoding $\pi \to \pi_a$ exists.

## Sources

- C. Palamidessi, "Comparing the expressive power of the synchronous and asynchronous π-calculi", *Mathematical Structures in Computer Science* 13(5) (2003), 685–719 (conference version: *POPL 1997*, 256–265).
