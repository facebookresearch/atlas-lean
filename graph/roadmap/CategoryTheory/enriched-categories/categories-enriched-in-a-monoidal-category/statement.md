# Categories enriched in a monoidal category: definition

Let $V$ be a monoidal category with unit $I$. A $V$-enriched category consists of objects, hom-objects $H(x,y)$ of $V$, maps $I\to H(x,x)$, and composition maps $H(x,y)\otimes H(y,z)\to H(x,z)$. Inserting either identity gives the corresponding unitor, and composing three factors in either order gives the same map after reassociation.

For an enriched category $A$, write $A(x,y)=H(x,y)$. Let $a$ denote the associator
from left to right bracketing and $l,r$ the left and right unitors. Write the identity
and composition maps as

$$
j_x:I\to A(x,x),\qquad
m_{xyz}:A(x,y)\otimes A(y,z)\to A(x,z).
$$

Here the first arrow to be applied occupies the first tensor factor. For all objects
$w,x,y,z$, writing $1$ for the identity on the indicated unchanged factor, the laws are

$$
\begin{aligned}
m_{xxy}\circ(j_x\otimes 1)&=l_{A(x,y)},\\
m_{xyy}\circ(1\otimes j_y)&=r_{A(x,y)},\\
m_{wyz}\circ(m_{wxy}\otimes 1)
&=m_{wxz}\circ(1\otimes m_{xyz})\circ a_{A(w,x),A(x,y),A(y,z)}.
\end{aligned}
$$

The objects need not form a small set. For an empty collection there are no components
or equations to specify.

## Sources

- Mathlib, [`CategoryTheory.EnrichedCategory`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/CategoryTheory/Enriched/Basic.lean#L59-L69 "CategoryTheory.EnrichedCategory").
- G. M. Kelly, [*Basic Concepts of Enriched Category Theory*](https://tac.mta.ca/tac/reprints/articles/10/tr10.pdf),
  Reprints in Theory and Applications of Categories 10 (2005), §§1.1–1.2, pp. 7–9,
  (1.1)–(1.4). Kelly writes the later arrow first. To read his diagrams in the convention
  here, write his $U\otimes W$ as $W\otimes U$, exchange the unitors and use the inverse
  associator on the reversed list. This is a choice of tensor notation, not a braiding.
