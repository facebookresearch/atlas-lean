# Products over endpoint pairs and their gaps recover the total ratio

Let $A$ be linearly ordered, $B$ a commutative group, $g:A\to B$ and $a,b\in A$. Enumerate a finite set of pairs in $A\times A$ lexicographically as $(u_1,v_1),\ldots,(u_k,v_k)$. For $k>0$ their gap pairs are $(a,u_1),(v_1,u_2),\ldots,(v_{k-1},u_k),(v_k,b)$; for $k=0$ the only gap pair is $(a,b)$. Multiply $g(t)/g(s)$ over the gap pairs $(s,t)$, then multiply by the product of $g(v_i)/g(u_i)$ over the original pairs. The result is $g(b)/g(a)$. The endpoints need not lie in order or define disjoint intervals.

## Idea

Walk from $a$ to $b$, traversing the gaps and original pairs alternately. Each intermediate value of $g$ occurs once as a numerator and once as a denominator. Commutativity permits collecting the two kinds of steps into separate products.

Source: Mathlib, [`Finset.prod_intervalGapsWithin_mul_prod_eq_div`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Gaps.lean#L58 "Finset.prod_intervalGapsWithin_mul_prod_eq_div").

## Statements

- [Products over endpoint pairs and their gaps recover the total ratio](statement.md)
