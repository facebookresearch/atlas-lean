# Total and partial heaps agree on the positive fractional assertion fragment

Expressions $e$ are variables, integer constants and null; none reads the heap. The positive fragment consists of the assertions

$$
a\;::=\;e=e'\;\mid\;e.f\mathrel{\overset{q}{\mapsto}}e'\;\mid\;a*a\;\mid\;a\wedge a\;\mid\;a\vee a,
\qquad q\in\mathbb{Q},\ 0<q\le 1 .
$$

Let $\sigma$ be an environment that is defined on the variables of $a$ and in which the address $e$ of every points-to of $a$ denotes an object identifier. Then for every [total heap $H$ and mask $\Pi$](permission-masks.md), with $H|_\Pi$ the restriction of $H$ to $\Pi$,

$$
 (H,\Pi,\sigma)\models_{\rm total} a
 \quad\Longleftrightarrow\quad (H|_\Pi,\sigma)\models_{\rm partial} a.
$$

The two semantics are the following, with $\iota=[\![e]\!]\sigma$ in each points-to; expressions have the same value $[\![e]\!]\sigma$ in both.

- **Total side.** $e=e'$ holds when $[\![e]\!]\sigma=[\![e']\!]\sigma$. The points-to $e.f\mathrel{\overset{q}{\mapsto}}e'$ holds when $\Pi(\iota,f)\ge q$ and $H(\iota,f)=[\![e']\!]\sigma$. $a*b$ holds in $(H,\Pi,\sigma)$ when $\Pi=\Pi_1*\Pi_2$ for compatible masks with $a$ holding in $(H,\Pi_1,\sigma)$ and $b$ in $(H,\Pi_2,\sigma)$: the star splits the mask and keeps the heap.
- **Partial side.** For a [partial heap with fractional permissions](../permission-accounting/permission-models.md) $h$, $e=e'$ holds as above. The points-to holds when $(\iota,f)$ is in the domain of $h$ and its entry $(v,r)$ has $v=[\![e']\!]\sigma$ and $r\ge q$. $a*b$ holds in $h$ when $h=h_1*h_2$ with $a$ holding in $h_1$ and $b$ in $h_2$, where $h_1*h_2$ is defined when, at every location of both domains, the two entries have the same value and [shares](../permission-accounting/fractional-and-counting-permission-models.md) adding to at most one; it then has the union of the domains, keeps the entries off their intersection and adds the shares on it.
- On both sides $\wedge$ and $\vee$ have their ordinary meanings.

The points-to is intuitionistic on both sides (at least the stated positive share, other cells unconstrained), not the exact singleton points-to of the partial-heap models. No expression of the fragment reads a field: an equality such as $e.f=e'$ would read $H$ at a location to which $\Pi$ may give no permission, and $H|_\Pi$ records no value there. Nothing bounds the support of $\Pi$, so $H|_\Pi$ may have infinitely many entries.

## Depends on

- [Total heaps, permission masks and restriction](permission-masks.md)
- [Partial heaps with permissions](../permission-accounting/permission-models.md)
- [Fractional and counting permission models](../permission-accounting/fractional-and-counting-permission-models.md)

## Proof depends on

By induction on the assertion, for all masks at once, using [restriction](permission-masks.md). Expressions read no heap, so equalities agree. A points-to holds on the total side exactly when $\Pi(\iota,f)\ge q>0$ and $H(\iota,f)=[\![e']\!]\sigma$, which is when $H|_\Pi$ has the entry $(H(\iota,f),\Pi(\iota,f))$ there, with share at least $q$. For a star, a split $\Pi=\Pi_1*\Pi_2$ gives $H|_\Pi=H|_{\Pi_1}*H|_{\Pi_2}$: both pieces carry the values of $H$, their shares add to $\Pi\le 1$, and, masks being non-negative, the positive support of $\Pi$ is the union of those of $\Pi_1$ and $\Pi_2$. Conversely, if $H|_\Pi=h_1*h_2$, let $\Pi_i(l)$ be the share of $h_i$ at $l$, and $0$ off the domain of $h_i$; then $\Pi_1*\Pi_2=\Pi$, and $H|_{\Pi_i}=h_i$ because a combination keeps the common value of its pieces, which is $H(l)$. Conjunction and disjunction follow from the induction hypothesis.

## Sources

- Matthew J. Parkinson and Alexander J. Summers, [*The Relationship Between Separation Logic and Implicit Dynamic Frames*](https://pm.inf.ethz.ch/publications/ParkinsonSummers11.pdf), ECOOP 2011, Definitions 1–3 (the separation-logic fragment, partial fractional heaps and their intuitionistic semantics, with the standing assumption that environments are defined where applied), Definitions 6–9 (total heaps, masks, restriction and the total-heap semantics), Lemma 1 (heap-independent expressions) and Theorem 1 (correctness of the total-heap semantics). Theorem 1 is stated for every separation-logic assertion, magic wand and intuitionistic implication included; the statement here restricts it to the fragment above.
