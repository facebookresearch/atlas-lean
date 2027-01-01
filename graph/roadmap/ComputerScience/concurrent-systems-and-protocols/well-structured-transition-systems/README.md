# Well-structured transition systems

## Cslib

- [WSTS](wsts.md)

## WSTS

- [Strongly Compatible](strongly-compatible.md)
- [Can Cover](can-cover.md)
- [Finitely Branching](finitely-branching.md)

## Place Transition Net

- [To WSTS](to-wsts.md)

## Reset nets and nested class memory automata

- [Coverability in reset nets is Ackermann-hard](reset-net-coverability-is-ackermann-hard.md)
- [Weak nested data class memory automata are well-structured](weak-nested-class-memory-automata-are-well-structured.md)
- [Coverability in reset nets reduces to nonemptiness of weak nested class memory automata](reset-net-coverability-reduces-to-weak-nested-automata.md)

## Notation

A transition system $(S, \to)$ consists of a state set $S$ and a step
relation ${\to} \subseteq S \times S$. Write $\to^*$ for its reflexive
transitive closure. For $s \in S$, write $\mathrm{Pred}(s) = \{x \in S \mid x \to s\}$
for the immediate predecessors of $s$. For $A \subseteq S$, write
$\mathrm{Pred}(A) = \bigcup_{s \in A} \mathrm{Pred}(s)$.

A quasi-order $\le$ on $S$ is reflexive and transitive. Write
${\uparrow}x = \{y \in S \mid x \le y\}$ and
${\uparrow}A = \bigcup_{x \in A} {\uparrow}x$. A set $I \subseteq S$ is
*upward closed* if $x \in I$ and $x \le y$ imply $y \in I$. A *basis* of
such a set is a set $I^b \subseteq S$ with $I = {\uparrow}I^b$.

Finite branching is a separate hypothesis, as in the
[finite reachability tree test for infinite runs](../../process-calculi/hierarchical-pi-calculus-terms/finite-reachability-tree-test.md),
not part of the definition of a well-structured transition system.

## Sources

- A. Finkel and Ph. Schnoebelen, "Well-structured transition systems everywhere!", *Theoretical Computer Science* 256(1–2):63–92, 2001: Definition 2.1, the definitions of upward-closed sets and bases in Section 2.1, Section 2.2, Definition 2.5, Definition 4.4 and the statement of the covering problem in Section 3.
