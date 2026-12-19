# Sangiorgi: higher-order processes compile into the first-order pi-calculus

Sending a process is no more powerful than sending a private name that triggers it: the translation of higher-order into first-order pi-calculus is fully abstract.

**Theorem (Sangiorgi, 1993).** Let the higher-order pi-calculus allow the communication of process abstractions, and define the compilation into the first-order pi-calculus that replaces the transmission of a process $P$ by the transmission of a fresh trigger name $m$ together with a replicated server $!\,m(\vec{x}).P$ at the sender side, with the receiver activating the process by an output on $m$. Then the compilation is sound and complete for barbed congruence: two higher-order processes are barbed congruent if and only if their compilations are barbed congruent in the first-order calculus. Hence higher-order communication can be eliminated without loss or gain of discriminating power.

## Expansion

A formalization needs both calculi, their reduction and labelled semantics, the compilation defined by structural recursion, and barbed congruence on each side. Soundness is proved by an operational correspondence showing that each higher-order step is matched by a bounded number of first-order steps and conversely.

Full abstraction requires the harder direction: from a first-order context separating the compilations one constructs a higher-order context separating the originals, which uses the fact that triggers are private and can only be used in the ways the compilation intends.

Key unstated prerequisites needed before this node is ready for formalization:

- The higher-order pi-calculus with process-passing, and its reduction and labelled semantics.
- The trigger-based compilation and its operational correspondence in both directions.
- The back-translation of first-order separating contexts into higher-order ones.

## Depends on

- [Strong barbed bisimilarity](strong-free-channel-barbed-bisimilarity/barbed-bisimilar.md)
- [Structural congruence of π-calculus processes](the-calculus-syntax-substitution-structural-cong/cong.md)

## Proof depends on

- [Strong barbed bisimilarity](strong-free-channel-barbed-bisimilarity/barbed-bisimilar.md)
- [Strong late equivalence is a congruence](../late-bisimulation-in-the-pi-calculus/strong-late-equivalence-is-a-congruence.md)
- [Structural congruence of π-calculus processes](the-calculus-syntax-substitution-structural-cong/cong.md)

## Sources

- D. Sangiorgi, "From π-calculus to higher-order π-calculus — and back", TAPSOFT 1993, Lecture Notes in Computer Science 668, Springer, 1993, 151–166, [https://doi.org/10.1007/3-540-56610-4_62](https://doi.org/10.1007/3-540-56610-4_62) (main theorems — the compilation and its full abstraction).
