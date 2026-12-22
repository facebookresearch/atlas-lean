# Telescoping endpoint ratios across interval gaps

Let $F$ consist of $k$ distinct endpoint pairs in a linearly ordered type $A$, let $a,b\in A$, and let $g:A\to G$ take values in a commutative group. Arrange the pairs in lexicographic order. Form a gap from $a$ to the first left endpoint, a gap between consecutive pairs from the preceding right endpoint to the following left endpoint, and a gap from the last right endpoint to $b$. If $F$ is empty, use just $(a,b)$. Take one factor $g(v)/g(u)$ for each of the $k+1$ gap positions $(u,v)$, counting separate positions even when their endpoint pairs are identical. Multiplying these factors by $\prod_{(u,v)\in F}g(v)/g(u)$ gives $g(b)/g(a)$.

## Idea

For $F=\{(1,0)\}$ and boundaries $a=0$, $b=1$, both gap positions are $(0,1)$. With $g(0)=1$ and $g(1)=2$ in the positive rationals, the two gaps and the original pair contribute $2\cdot2\cdot(1/2)=2$. Keeping just one copy of the gap would incorrectly give $1$.

## Statements

- [Telescoping endpoint ratios across interval gaps](statement.md) — `Finset.prod_intervalGapsWithin_mul_prod_eq_div`.
