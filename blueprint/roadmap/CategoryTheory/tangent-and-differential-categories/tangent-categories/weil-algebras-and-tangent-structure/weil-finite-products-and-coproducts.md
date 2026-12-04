# Finite products and coproducts of Weil algebras

Let $k$ be a field; all algebras are commutative and unital. A **Weil algebra** over $k$ is an
augmented $k$-algebra $B$, with augmentation a $k$-algebra homomorphism $\varepsilon_B:B\to k$,
such that $B$ is finite-dimensional as a $k$-vector space and every element of the augmentation
ideal $\ker\varepsilon_B$ is nilpotent; equivalently, $B$ is a finite-dimensional local
$k$-algebra with residue field $k$. **Weil** is the category of Weil algebras over $k$ whose
morphisms $f:B\to C$ are the augmentation-preserving $k$-algebra homomorphisms,
$\varepsilon_C\circ f=\varepsilon_B$; it is a full subcategory of the category of augmented
$k$-algebras. Every Weil algebra has a presentation $B=k[b_1,\ldots,b_m]/Q_B$ in which the
augmentation sends each generator to $0$, and a morphism is determined by the images of the
generators, which are polynomials without constant term. Then:

1. The field $k$, augmented by the identity, is a zero object of Weil: for every Weil algebra $A$
   the augmentation $\varepsilon_A:A\to k$ and the unit $\eta_A:k\to A$ are the unique morphisms to
   and from $k$.
2. Weil has all finite products. The empty product is $k$, and the product of $A$ and $B$ is the
   pullback $A\times_kB$ of $\varepsilon_A$ and $\varepsilon_B$, computed in augmented
   $k$-algebras. In presentations,
   $A\times B=k[a_1,\ldots,a_m,b_1,\ldots,b_n]/\bigl(Q_A\cup Q_B\cup\{a_ib_j\}\bigr)$
   for $A=k[a_1,\ldots,a_m]/Q_A$ and $B=k[b_1,\ldots,b_n]/Q_B$.
3. Weil has all finite coproducts, given by the tensor product: the coproduct of $A$ and $B$ is
   $A\otimes_kB=k[a_1,\ldots,a_m,b_1,\ldots,b_n]/(Q_A\cup Q_B)$, and the empty coproduct is $k$.
4. For every Weil algebra $A$ the functor $A\otimes-:\mathbf{Weil}\to\mathbf{Weil}$ preserves
   finite connected limits.

In particular, for Weil algebras $A$, $B$ and $C$ the square with vertices
$A\otimes(B\times C)$, $A\otimes B$, $A\otimes C$ and $A$, and with edges $A\otimes\pi_B$,
$A\otimes\pi_C$, $A\otimes\varepsilon_B$ and $A\otimes\varepsilon_C$, is a pullback in Weil; these
squares are the **foundational pullbacks**. For $W=k[x]/(x^2)$ the $n$-th power and copower are

$$
W^n=k[x_1,\ldots,x_n]/(x_ix_j:i\le j),\qquad nW=k[x_1,\ldots,x_n]/(x_i^2:1\le i\le n).
$$

## Depends on

- [Category](../../../categories-and-functors/category.md)
- [Field](../../../../Algebra/rings-and-fields/field.md)
- [Finitely generated module](../../../../RingTheory/modules/finitely-generated-module.md)
- [Terminal object](../../../limits-and-colimits/shapes-of-limits/terminal-object.md)
- [Limit of a diagram](../../../limits-and-colimits/limits-of-diagrams/limit-of-diagram.md)

## Proof depends on

## Sources

- P. Leung, *Classifying tangent structures using Weil algebras*, Theory and Applications of
  Categories 32 (2017), no. 9, 286–337, §3: Definition 3.1 and Remark 3.2 (Weil algebras),
  Definition 3.3 and Remark 3.4 (the category Weil), Remark 3.6 and the notes after Examples 3.7
  (presentations), Lemma 3.8 (zero object), Proposition 3.9 (finite
  products), Proposition 3.14 ($A\otimes-$ preserves finite connected limits), Proposition 3.15
  (finite coproducts), Lemma 3.16 and the paragraph after it (presentations, $W^n$ and $nW$),
  Definition 3.17 and Remark 3.18 (foundational pullbacks).
  [TAC](http://www.tac.mta.ca/tac/volumes/32/9/32-09abs.html).
