# Telescoping endpoint ratios across interval gaps

Let $F$ consist of $k$ distinct endpoint pairs in a linearly ordered type $A$, let $a,b\in A$, and let $g:A\to G$ take values in a commutative group. Arrange the pairs in lexicographic order. Form a gap from $a$ to the first left endpoint, a gap between consecutive pairs from the preceding right endpoint to the following left endpoint, and a gap from the last right endpoint to $b$. If $F$ is empty, use just $(a,b)$. Take one factor $g(v)/g(u)$ for each of the $k+1$ gap positions $(u,v)$, counting separate positions even when their endpoint pairs are identical. Multiplying these factors by $\prod_{(u,v)\in F}g(v)/g(u)$ gives $g(b)/g(a)$.

Source: Mathlib, [`Finset.prod_intervalGapsWithin_mul_prod_eq_div`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Gaps.lean#L58 "Finset.prod_intervalGapsWithin_mul_prod_eq_div").
