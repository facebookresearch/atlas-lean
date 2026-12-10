# Fractional points-to separates accessibility from the field value

Let $e,e'$ be heap-independent expressions (variables, integer constants and null), $f$ a field, $q$ a rational with $0<q\le 1$, and $\sigma$ an environment that is defined on the variables of $e$ and $e'$ and in which $e$ denotes an object identifier $\iota=[\![e]\!]\sigma$. In the intuitionistic total-heap semantics, for every [total heap $H$ and mask $\Pi$](permission-masks.md),

$$
(H,\Pi,\sigma)\models e.f\mathrel{\overset{q}{\mapsto}} e'
\quad\Longleftrightarrow\quad
(H,\Pi,\sigma)\models\operatorname{acc}(e.f,q)\;*\;(e.f=e').
$$

The assertions involved are read as follows:

- $e.f\mathrel{\overset{q}{\mapsto}}e'$ holds when $\Pi(\iota,f)\ge q$ and $H(\iota,f)=[\![e']\!]\sigma$: at least the share $q$ of the cell, with that value;
- $\operatorname{acc}(e.f,q)$ holds when $\Pi(\iota,f)\ge q$;
- $e.f=e'$ is an equality between the heap-dependent expression $e.f$ and $e'$; the expression $e.f$ evaluates to $H(\iota,f)$ in the total heap whatever the mask, so the equality reads the value and holds without any permission;
- $A*B$ holds when $\Pi=\Pi_1*\Pi_2$ for compatible masks $\Pi_1,\Pi_2$ with $(H,\Pi_1,\sigma)\models A$ and $(H,\Pi_2,\sigma)\models B$: the star splits the mask and interprets both sides in the same total heap.

The points-to is intuitionistic: it asks for at least the share $q$ and says nothing about other cells. This is **not** a statement that the owned heap is a singleton.

## Depends on

- [Total heaps, permission masks and restriction](permission-masks.md)

## Proof depends on

From left to right, give the accessibility side the whole mask and the equality side the zero mask; the equality holds in the same total heap. Conversely, in a split $\Pi=\Pi_1*\Pi_2$ with $\Pi_1(\iota,f)\ge q$ the share $\Pi(\iota,f)=\Pi_1(\iota,f)+\Pi_2(\iota,f)$ is at least $q$, because masks are non-negative, and the equality side gives $H(\iota,f)=[\![e']\!]\sigma$ in the same heap.

## Sources

- Matthew J. Parkinson and Alexander J. Summers, [*The Relationship Between Separation Logic and Implicit Dynamic Frames*](https://pm.inf.ethz.ch/publications/ParkinsonSummers11.pdf), ECOOP 2011, Definition 5 (expressions $E.f$ that read the heap, accessibility predicates), Definition 6 (evaluation $[\![E.f]\!]_{\sigma,H}=H[[\![E]\!]_{\sigma,H},f]$), Definition 9 (the total-heap semantics of points-to, $\operatorname{acc}$, equality and $*$) and Proposition 3, which gives this equivalence.
