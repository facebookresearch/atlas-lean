# Thickness of exact-category acyclic complexes with boundedness conditions

Let $\mathcal E$ be an exact category. Write $K^+(\mathcal E)$,
$K^-(\mathcal E)$ and $K^b(\mathcal E)$ for the homotopy categories
of bounded below, bounded above and bounded cochain complexes,
respectively. The morphisms are cochain maps modulo homotopy.
In each, $\operatorname{Ac}^*(\mathcal E)$ is the full subcategory
of acyclic complexes for the chosen exact structure. The following
are equivalent:

1. $\operatorname{Ac}^+(\mathcal E)$ and $\operatorname{Ac}^-(\mathcal E)$ are thick in their respective homotopy categories.
2. $\operatorname{Ac}^b(\mathcal E)$ is thick in $K^b(\mathcal E)$.
3. $\mathcal E$ is weakly idempotent complete.

Thick means triangulated and closed under isomorphisms and direct
summands in the indicated category.

## Proof sketch

Acyclicity is closed under shifts, finite sums and cones. For a
bounded below homotopy retract $X$ of an acyclic $Y$, take maps
$f:X\to Y$, $s:Y\to X$ with $sf-1_X=d h+h d$. Form the acyclic
contractible complex $I(X)^n=X^n\oplus X^{n+1}$ with differential
$(x,y)\mapsto(y,0)$. The cochain map $(f,1,d_X):X\to Y\oplus I(X)$
has a strict retraction with component $(s^n,-d_X^{n-1}h^n,-h^{n+1})$.
Thus the retraction may be treated as a strict split pair.

Start below the lower bound with zero cycle objects. The split
maps between the two complexes are admissible by weak idempotent
completeness. At each step, a split pair on the constructed cycle
objects intertwines their maps into the degree terms. The composite
of the cycle inclusion for $X$ with the split monomorphism into $Y$
is admissible, as it also factors through the admissible cycle
inclusion for $Y$. Cancellation gives an admissible cycle inclusion
for $X$. Taking its cokernel gives the next cycle object; the split
maps descend by the cokernel universal property, and the next
differential factors through it. This inductively gives acyclicity.
Duality treats the bounded above case, and intersecting yields the
bounded case.

Conversely, if $t s=1_B$ with $s:B\to A$ and $t:A\to B$, the bounded
complex $B\xrightarrow{s}A\xrightarrow{1-st}A\xrightarrow{t}B$
is contractible (the reverse homotopy components are $t,1-st,s$).
Thickness in $K^b$ makes it acyclic because it is isomorphic to zero.
The last differential $t$ has a kernel, as required.

## Depends on

- [Quillen exact categories](../../../not-yet-classified/basic/exact-category.md)
- [Cochain complexes](../../complexes-and-homology/cochain-complex.md)
- [Homotopy equivalence of homological complexes](../homotopy-category-of-complexes/chain-homotopy-equivalence.md)
- [Acyclic complexes in an exact category](acyclic-cochain-complex.md)
- [Weak idempotent completeness](weak-idempotent-completeness.md)

## Proof depends on

- [The cone of a map between exact-category acyclic complexes is acyclic](cone-of-acyclic-complexes.md)
- [Admissibility of split maps detects weak idempotent completeness](split-maps-are-admissible.md)
- [Admissible cancellation detects weak idempotent completeness](admissible-cancellation-without-kernels.md)

## Sources

- T. Bühler, *Exact Categories*, Expositiones Mathematicae 28 (2010), 1–69 — [published article](https://doi.org/10.1016/j.exmath.2009.04.004); Lemma 10.7, Definitions 10.12–10.13 and Proposition 10.14 ([author version](https://arxiv.org/abs/0811.1480)).
