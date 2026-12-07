# Pre-injective cellular automata over a group

Let $G$ be a countable group and $A$, $B$ finite nonempty sets. Two configurations $x_1, x_2 \in A^G$ are
*almost equal* if they coincide outside a finite subset of $G$; this is an equivalence relation. A
[cellular automaton](cellular-automata-on-groups.md) $\tau \colon X \to Y$ between subshifts
$X \subseteq A^G$ and $Y \subseteq B^G$ is *pre-injective* if no two distinct almost equal configurations
$x_1, x_2 \in X$ satisfy $\tau(x_1) = \tau(x_2)$.

A *diamond* of $\tau$ is a pair $(x_1, x_2) \in X \times X$ of distinct, almost equal configurations with
$\tau(x_1) = \tau(x_2)$; its *support* is the nonempty finite set $\{g \in G : x_1(g) \ne x_2(g)\}$. So $\tau$ is
pre-injective exactly when it has no diamond. Every injective cellular automaton is pre-injective, but not
conversely: see [the XOR cellular automaton](xor-pre-injective-not-injective.md). The lattice
[Garden-of-Eden theorem](../part-01/garden-of-eden-theorem.md) uses an injectivity-on-finite-configurations formulation.

## Depends on

- [Cellular automata between subshifts over a group](cellular-automata-on-groups.md)

## Proof depends on

None beyond the definitions listed above; the argument is given on this page.

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, "The Garden of Eden theorem: old and new", [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2): §3.5 (almost equal configurations, Definition 3.14, and the paragraph on diamonds, which cites D. Lind and B. Marcus, *An introduction to symbolic dynamics and coding*, Cambridge University Press, 1995, Definition 8.1.15).
