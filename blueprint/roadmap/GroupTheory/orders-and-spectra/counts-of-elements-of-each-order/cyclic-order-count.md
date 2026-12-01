# Elements of a given order in a finite cyclic group

Let $G$ be a finite cyclic group and let $d$ be a natural number dividing $|G|$. Then

$$
\bigl|\{g\in G:o(g)=d\}\bigr|=\varphi(d),
$$

where $\varphi$ is Euler's totient function. Since $|G|>0$, the divisibility hypothesis implies $d>0$. In particular, the identity is the unique element of order $1$.

## Sources

- Mathlib, [`IsCyclic.card_orderOf_eq_totient`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/GroupTheory/SpecificGroups/Cyclic.lean#L155 "IsCyclic.card_orderOf_eq_totient").
