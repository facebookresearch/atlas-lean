# Garden of Eden configurations and patterns over a group

Let $G$ be a countable group, $A$ and $B$ finite nonempty sets, $X \subseteq A^G$ and $Y \subseteq B^G$ subshifts,
and $\tau \colon X \to Y$ a [cellular automaton](cellular-automata-on-groups.md). A configuration $y \in Y$ is a
*Garden of Eden configuration* of $\tau$ if $y \notin \tau(X)$. A [pattern](finite-patterns-and-cylinders.md)
$p \in \mathcal{P}(G, B)$ is a *Garden of Eden pattern* of $\tau$ if it appears in $Y$ but not in $\tau(X)$: some
$y \in Y$ has $y|_{\operatorname{supp}(p)} = p$, and no $x \in X$ has $\tau(x)|_{\operatorname{supp}(p)} = p$.

The Garden of Eden configurations form a shift-invariant subset of $Y$, the Garden of Eden patterns a
shift-invariant subset of $\mathcal{P}(G, B)$, and every $y \in Y$ that extends a Garden of Eden pattern is a Garden
of Eden configuration. For instance the word $01001$ on the support $\{0, 1, 2, 3, 4\}$ is a Garden of Eden pattern
of the majority-vote automaton on $\{0, 1\}^{\mathbb{Z}}$, $\tau(x)(n) = 1$ exactly when
$x(n - 1) + x(n) + x(n + 1) \ge 2$. For $G = \mathbb{Z}^d$ and the full shift these are the Garden-of-Eden
configurations of [finite, periodic and Garden-of-Eden configurations](../finite-periodic-and-garden-of-eden-configurations.md).

## Depends on

- [Cellular automata between subshifts over a group](cellular-automata-on-groups.md)
- [Finite patterns and cylinders over a group](finite-patterns-and-cylinders.md)

## Proof depends on

None beyond the definitions listed above; the argument is given on this page.

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, "The Garden of Eden theorem: old and new", [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2): §3.4 (definitions of Garden of Eden configurations and patterns, where "$p \in \mathcal{P}(G, A)$" in the last remark should read $\mathcal{P}(G, B)$; Example 3.12).
