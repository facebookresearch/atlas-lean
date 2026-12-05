# Composition of cellular automata over a group

Let $G$ be a countable group, $A$, $B$, $C$ finite nonempty sets, and $X \subseteq A^G$, $Y \subseteq B^G$,
$Z \subseteq C^G$ subshifts. If $\tau \colon X \to Y$ and $\sigma \colon Y \to Z$ are
[cellular automata](cellular-automata-on-groups.md), then $\sigma \circ \tau \colon X \to Z$ is a cellular automaton.

With the identity maps, which are cellular automata with memory set $\{1_G\}$, the subshifts over $G$ and the
cellular automata between them form a category.

**Proof sketch.** Choose memory sets $S$, $T$ and local maps $\mu$, $\nu$ for $\tau$, $\sigma$, respectively.
A local-rule proof uses the finite set $TS = \{ts : t \in T,\ s \in S\}$ and defines

$$\kappa(q) = \nu\big(t \mapsto \mu(s \mapsto q(ts))\big) \qquad (q \in A^{TS}).$$

For $x \in X$ and $g \in G$,
$\sigma(\tau(x))(g) = \nu(t \mapsto \tau(x)(gt)) = \nu(t \mapsto \mu(s \mapsto x(gts))) = \kappa((g^{-1}x)|_{TS})$,
since $(g^{-1}x)(ts) = x(gts)$. Thus $\kappa$ is a local defining map for the composite.

## Depends on

- [Cellular automata between subshifts over a group](cellular-automata-on-groups.md)

## Informally uses

- [Curtis–Hedlund–Lyndon theorem over countable groups](curtis-hedlund-lyndon-on-groups.md)

## Proof depends on

None beyond the definitions listed above; the argument is given on this page.

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, "The Garden of Eden theorem: old and new", [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2): §3.3, Proposition 3.9 (proved there from Theorem 3.8 rather than by the local formula) and Remark 3.10; Example 3.5 (the identity).
