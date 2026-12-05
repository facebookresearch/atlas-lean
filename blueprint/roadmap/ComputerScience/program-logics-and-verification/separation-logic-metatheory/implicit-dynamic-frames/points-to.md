# Fractional points-to separates accessibility from the field value

In the intuitionistic total-heap semantics, let $e,e'$ be heap-independent expressions, let $e$ denote an object, and fix a field $f$ and rational permission $0<q\le 1$. Fractional points-to is equivalent to the separating conjunction of accessibility and the observed equality:

$$
e.f\mathrel{\overset{q}{\mapsto}} e'
\quad\equiv\quad \operatorname{acc}(e.f,q)\;*\;(e.f=e').
$$

Accessibility requires at least $q$ permission on the cell; equality compares the field value in the total heap and does not itself consume permission. The star splits the mask into compatible masks whose sum is the original one and interprets both assertions in the same total heap. This is **not** a statement that the owned heap is a singleton.

## Depends on

- [Total heaps, permission masks and restriction](permission-masks.md)

## Proof depends on

From left to right, give the accessibility side the whole mask and the equality side zero. Conversely the accessibility share in any split is at most that of the whole mask; the equality is about the same heap on both sides.

## Sources

- Matthew J. Parkinson and Alexander J. Summers, [*The Relationship Between Separation Logic and Implicit Dynamic Frames*](https://pm.inf.ethz.ch/publications/ParkinsonSummers11.pdf), ECOOP 2011, Definition 9 and Proposition 3, which gives this equivalence.
