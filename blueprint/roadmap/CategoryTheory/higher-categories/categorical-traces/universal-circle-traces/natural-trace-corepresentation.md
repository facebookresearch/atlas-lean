# Universal automorphism traces corepresent natural trace maps

On the category of $U$-small rigid symmetric monoidal $\infty$-categories, use
$\mathrm{LI}(C)=\operatorname{Map}(S^1,C^{\simeq})$ and $E(C)=\operatorname{End}_C(1)$.
In an enclosing universe the natural transformation space
$\operatorname{Map}(\mathrm{LI},E)$ is equivalent to $\operatorname{End}_W(1)$
for $W=\mathrm{Fr}^{\mathrm{rig}}(B\mathbb Z)$. The universal trace $z$
corresponds to the transformation whose restriction to automorphisms of each
fixed object agrees with the trace in the homotopy category of spaces;
that condition determines its component.

## Proof sketch

The walking automorphism corepresents the covariant space-valued functor
$\mathrm{LI}$. Apply Yoneda on the opposite of the category of rigid symmetric
monoidal $\infty$-categories, evaluating at the universal pair $(x,u)$.
Symmetric monoidal functors preserve evaluation and coevaluation, so the
transformation corresponding to $z$ restricts to the trace at each object.
Conversely, the same condition at the universal pair identifies its value
with $z$ in $\pi_0\operatorname{End}_W(1)$. This space-valued corepresentation
is distinct from the full higher oplax trace construction.

## Depends on

- [The rigid walking automorphism and its universal trace](walking-automorphism.md)
- [Trace of an endomorphism of a dualizable object](../categorical-trace.md)

## Proof depends on

- [Higher Yoneda evaluation for arbitrary presheaves](../../infinity-category-theory/yoneda-and-presheaves/infinity-yoneda-evaluation.md)

## Sources

- Bertrand Toën and Gabriele Vezzosi, *Caractères de Chern, traces équivariantes et géométrie algébrique dérivée*, Selecta Mathematica 21 (2015), 449–554, [DOI](https://doi.org/10.1007/s00029-014-0158-6), [author edition](https://arxiv.org/pdf/0903.3292v2), Proposition 2.17 and its proof, pp. 40–41.
