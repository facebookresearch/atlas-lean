# Cellular automata between subshifts over a group

Let $G$ be a countable group, $A$ and $B$ finite nonempty sets, and $X \subseteq A^G$, $Y \subseteq B^G$
[subshifts](subshifts-on-groups.md). A map $\tau \colon X \to Y$ is a *cellular automaton* if there are a finite
set $S \subseteq G$ and a map $\mu \colon A^S \to B$ such that

$$\tau(x)(g) = \mu\big((g^{-1}x)|_S\big) \qquad \text{for all } x \in X,\ g \in G,$$

that is, $\tau(x)(g) = \mu(s \mapsto x(gs))$. Such an $S$ is a *memory set* and $\mu$ a *local defining map* of
$\tau$.

The value $\tau(x)(g)$ depends only on the [pattern](finite-patterns-and-cylinders.md) $x|_{gS}$. Every finite
$S' \supseteq S$ is again a memory set, with local map $q \mapsto \mu(q|_S)$, so memory sets are not unique, and a
memory set may be taken to contain $1_G$. The same formula defines a cellular automaton $A^G \to B^G$ extending
$\tau$, so the cellular automata $X \to Y$ are the restrictions to $X$ of the cellular automata $A^G \to B^G$
that map $X$ into $Y$. On a proper subshift the local map need not be unique either: on the golden mean subshift
the elementary rules $153$ and $17$ restrict to the same map.

Examples: the identity of $X$ (memory set $\{1_G\}$, local map the identity of $A$); for $s \in G$, the map
$x \mapsto x \circ R_s$, $R_s(h) = hs$, from $X$ onto the subshift $\{x \circ R_s : x \in X\}$ (memory set
$\{s\}$), which is the shift $x \mapsto s^{-1}x$ when $s$ is central; and, for $G = \mathbb{Z}$, the
[elementary cellular automata](../elementary-cellular-automata-and-wolfram-numbers.md), whose memory set is
$\{-1, 0, 1\}$. For $G = \mathbb{Z}^d$, $A = B$ and $X = Y = A^G$, a memory set $S = \{\vec x_1, \dots, \vec x_n\}$ is
the neighborhood of the [cellular automata on $\mathbb{Z}^d$](../cellular-automata-on-z-d.md), whose rule reads
$x(\vec v + \vec x_i)$. Whether a cellular automaton has a least memory set is the subject of
[the minimal memory set on the full shift](minimal-memory-set-on-the-full-shift.md).

## Expansion

Statement prerequisites:

- [Subshifts over monoids and groups](subshifts-on-groups.md)
- [Finite patterns and cylinders](finite-patterns-and-cylinders.md)

Proof prerequisites:

None beyond the definitions listed above; the argument is given on this page.

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, "The Garden of Eden theorem: old and new", [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2): §3.1 (Definition 3.1 and equation (3.1), the remarks after it, Remark 3.4, Examples 3.5 to 3.7).
