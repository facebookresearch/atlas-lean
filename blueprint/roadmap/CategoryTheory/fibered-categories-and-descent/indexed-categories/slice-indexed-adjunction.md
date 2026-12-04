# Indexed slice adjunction of a pullback-preserving left adjoint

Let $\mathcal S,\mathcal E$ be categories with pullbacks, and let
$F:\mathcal S\to\mathcal E$ be left adjoint to $G:\mathcal E\to\mathcal S$.
Suppose $F$ preserves pullbacks. The **indexed slice adjunction** is the
$\mathcal S$-indexed adjunction between the indexings with fibres
$\mathcal S/B$ and $\mathcal E/FB$, whose left fibre functor is

$$
F_B(a:U\to B)=(Fa:FU\to FB).
$$

Writing $\eta:1_{\mathcal S}\to GF$ for the unit, its right fibre functor sends
$x:X\to FB$ to the pullback of $Gx$ along $\eta_B$:

$$
G_B(x)=\bigl(GX\times_{GFB}B\longrightarrow B\bigr).
$$

Reindexing in the two families is pullback along $f:A\to B$ and $Ff$, respectively.
The canonical reindexing isomorphism for the left functor comes from $F$ preserving
pullbacks. For the right functor it comes from $G$ preserving pullbacks and naturality
of $\eta$. The unit and counit are the vertical transformations of the canonical
slice adjunctions $F_B\dashv G_B$.

For a [geometric morphism](../../topos-theory/geometric-morphisms/connectedness-properties-of-geometric-morphisms/geometric-morphism.md)
$p:\mathcal E\to\mathcal S$, applying this construction to
$p^*\dashv p_*$ specifies the indexed inverse and direct images. The construction itself
requires only the displayed ordinary-category hypotheses, not toposes, boundedness,
connectedness or natural number objects.

## Depends on

- [Indexed category](indexed-category.md)
- [Indexed functor](indexed-functor.md)
- [Indexed adjunction](indexed-adjunction.md)
- [Slice adjunction induced by a left adjoint](../../constructions-of-categories/slice-adjunction-of-a-left-adjoint.md)
- [Adjunction](../../adjunctions-and-kan-extensions/adjunction.md)

## Proof depends on

## Sources

- B. Jacobs, *Categorical Logic and Type Theory*, North-Holland, 1999,
  Lemma 1.7.5, Definition 1.8.6 and Lemma 1.8.9: pullback-preserving functors on
  codomain fibrations and assembly of fibre adjunctions by the canonical
  Beck–Chevalley comparisons. [Book](https://www.cs.ru.nl/B.Jacobs/CLT/bookinfo.html).
- Mathlib's [`CategoryTheory.Over.postAdjunctionLeft`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/Over/Pullback.lean#L125 "CategoryTheory.Over.postAdjunctionLeft")
  supplies the literal fibre adjunction and pullback formula.
