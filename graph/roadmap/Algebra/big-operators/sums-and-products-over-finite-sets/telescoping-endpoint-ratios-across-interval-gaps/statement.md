# Telescoping endpoint ratios across interval gaps

Let $F$ be a finite set of $k$ endpoint pairs in a linear order, let $a,b$ be boundary points, and let $g$ take values in a commutative group. Sort the pairs lexicographically. Insert a gap from $a$ to the first left endpoint, one from each right endpoint to the next left endpoint, and one from the last right endpoint to $b$; if $F$ is empty there is just the gap $(a,b)$. Multiply $g(v)/g(u)$ over the gaps $(u,v)$ and over the original pairs. The result is $g(b)/g(a)$.

Source: Mathlib, [`Finset.prod_intervalGapsWithin_mul_prod_eq_div`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/BigOperators/Group/Finset/Gaps.lean#L58 "Finset.prod_intervalGapsWithin_mul_prod_eq_div").
