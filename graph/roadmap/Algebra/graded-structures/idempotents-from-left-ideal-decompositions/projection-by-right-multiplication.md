# Right multiplication gives the projection onto a left ideal

Let $R$ be a unital semiring and let $R=\bigoplus_{i\in I} V_i$ be an internal direct sum of left ideals as left $R$-modules, where $I$ has decidable equality. Denote the $i$th coordinate map by $\pi_i$ and regard its values as elements of $R$. Set $e_i=\pi_i(1_R)$. Then for every $x\in R$ and $i\in I$,

$$\pi_i(x)=x e_i.$$

The multiplier $e_i$ goes on the **right**. No commutativity or centrality is assumed, and the formula does not require $I$ to be finite.

## Sources

- D. Bump, [*Lecture 10. Wedderburn’s Theorem (I)*](http://sporadic.stanford.edu/Math122/lecture10.pdf), 12 May 2020, proof immediately following the slide “Central orthogonal idempotents”, for the formula on a finite ring decomposition with central orthogonal idempotents. The pinned projection formula concerns left ideals and does not impose centrality.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [DirectSum.decompose_eq_mul_idempotent](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/DirectSum/Idempotents.lean#L36 "DirectSum.decompose_eq_mul_idempotent").
