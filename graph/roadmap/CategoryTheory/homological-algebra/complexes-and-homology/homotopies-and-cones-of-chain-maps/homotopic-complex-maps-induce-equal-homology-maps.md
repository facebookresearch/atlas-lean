# Homotopic complex maps induce equal homology maps

Let $K$ and $L$ be homological complexes of the same shape on an index set $I$ in a preadditive category. The shape specifies the allowed differentials, with at most one incoming and one outgoing direction at each index. Fix $i\in I$ at which both complexes have homology. Write $H_i(f)$ for the map on degree-$i$ homology induced by a morphism of complexes $f$.

Suppose $f,g:K\to L$ are homotopic morphisms of complexes. This means there are maps $h_{ab}:K_a\to L_b$, zero unless the shape allows a differential from $b$ to $a$, with

$$
f_a-g_a=h_{ba}\circ d^K_{ab}+d^L_{ca}\circ h_{ac}
$$

at each $a\in I$. Here $a\to b$ and $c\to a$ are the allowed differential directions at $a$; a term with no such direction is zero. Then

$$
H_i(f)=H_i(g):H_i(K)\longrightarrow H_i(L).
$$

## Sources

- Mathlib, [`Homotopy.homologyMap_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Homotopy.lean#L939-L942), with [the ambient category and complexes](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Homotopy.lean#L893-L894) and [the homotopy convention](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/Homotopy.lean#L121-L128).
