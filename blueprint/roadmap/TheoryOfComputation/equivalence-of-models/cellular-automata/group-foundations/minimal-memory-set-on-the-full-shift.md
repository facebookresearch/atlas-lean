# Minimal memory set of a cellular automaton on the full shift

Let $G$ be a countable group, $A$ and $B$ finite nonempty sets, $Y \subseteq B^G$ a subshift, and
$\tau \colon A^G \to Y$ a [cellular automaton](cellular-automata-on-groups.md) whose domain is the full shift. If
$S_1$ and $S_2$ are memory sets of $\tau$, so is $S_1 \cap S_2$. Consequently $\tau$ has a memory set $S_0$
contained in every memory set of $\tau$; it is the unique memory set of minimal cardinality.

The full-shift hypothesis cannot be dropped. Let $G$ be nontrivial, $s \in G \setminus \{1_G\}$, $A = \{0, 1\}$,
and let $X \subseteq A^G$ be the subshift of the two constant configurations. Its identity map has the memory
sets $\{1_G\}$ and $\{s\}$, since $x(gs) = x(g)$ for constant $x$, but not $\emptyset$, since a cellular
automaton with empty memory set is constant. So it has two memory sets of minimal cardinality, and the
intersection of two memory sets need not be one. The cited survey asserts the uniqueness, by the intersection
argument, for cellular automata between arbitrary subshifts; that assertion holds for a full-shift domain.

**Proof sketch.** Let $\mu_1, \mu_2$ be local maps for $S_1, S_2$. Applying the defining formula at $1_G$ to
$g^{-1}x$ gives $\tau(x)(g) = \tau(g^{-1}x)(1_G)$, so it suffices to show that $\tau(x)(1_G)$ depends only on
$x|_{S_1 \cap S_2}$. Let $x, y$ agree on $S_1 \cap S_2$, and let $z$ equal $x$ on $S_1$ and $y$ off $S_1$; $z$ is
a configuration because the domain is the full shift. Then $z|_{S_1} = x|_{S_1}$ and $z|_{S_2} = y|_{S_2}$, so
$\tau(x)(1_G) = \mu_1(z|_{S_1}) = \tau(z)(1_G) = \mu_2(z|_{S_2}) = \tau(y)(1_G)$. As $A$ is nonempty, every
$q \in A^{S_1 \cap S_2}$ extends to a configuration $x$, and $\mu(q) = \tau(x)(1_G)$ is a local map for
$S_1 \cap S_2$. For the least memory set, fix a memory set $S'$: the memory sets inside $S'$ are finitely many and
closed under intersection, so their intersection $S_0$ is a memory set, and for any memory set $S$,
$S_0 \subseteq S \cap S' \subseteq S$.

## Depends on

- [Cellular automata between subshifts over a group](cellular-automata-on-groups.md)
- [Subshifts over a countable group](subshifts-on-groups.md)

## Proof depends on

None beyond the definitions listed above; the argument is given on this page.

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, "The Garden of Eden theorem: old and new", [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2): §3.1 (the paragraph after Definition 3.1, whose uniqueness claim is corrected here as stated).
