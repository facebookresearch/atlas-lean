# An initial object from a functorial weak initial object

Let C be an idempotent-complete category and X an object. Suppose there is a functor F:C→(X/C) whose composite with the forgetful functor is the identity of C. The map e:X→X supplied by F(X) is idempotent, and its splitting object is initial in C.

## Proof sketch


The undercategory (X/C) has objects a:X→Y and morphisms h:Y→Y′ satisfying h a=a′. Write a_Y:X→Y for the maps supplied by F. Naturality gives e=a_X and e²=e. Split e=i r with r i=id on X1. Naturality on r gives a_X1=r. For any h:X1→Y, naturality gives h r=a_Y, hence h=a_Y i. The map a_Y i supplies existence and this equality proves uniqueness.

## Depends on

- [Category](../../../CategoryTheory/categories-and-functors/category.md)
- [Functor](../../../CategoryTheory/categories-and-functors/functor.md)

## Sources

- B. Bhatt and P. Scholze, Prisms and prismatic cohomology, Annals of Mathematics 196 (2022), 1135–1275; arXiv:1905.08229 — [source edition](https://arxiv.org/abs/1905.08229), Lemma 7.8 and proof, printed 58–59.
- Mathlib, pinned definitions of [Under](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Comma/Over/Basic.lean#L631) and [IsIdempotentComplete](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Idempotents/Basic.lean#L53).
