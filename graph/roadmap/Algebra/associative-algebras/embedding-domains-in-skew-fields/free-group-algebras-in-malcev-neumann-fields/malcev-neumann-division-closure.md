# Division closure of an embedded group ring

Let $K$ and $S$ be division rings, meaning nonzero associative unital rings in which every nonzero element is invertible. For a group $G$, the ordinary group ring $K[G]$ consists of finite sums $\sum_{g\in G}g a_g$ with $a_g\in K$, with coefficientwise addition and multiplication determined by $(g a)(h b)=(gh)(ab)$. Given an injective unital ring homomorphism $\iota:K[G]\to S$, the division closure of $\iota(K[G])$ in $S$ is the intersection of all unital subrings $T$ of $S$ that contain $\iota(K[G])$ and contain $t^{-1}$ for every nonzero $t\in T$, with the inverse taken in $S$.

Mathlib calls a division subring of $S$ a [subfield](../../../rings-and-fields/subfield.md), even when $S$ is not commutative, and uses $0^{-1}=0$. Its `Subfield.closure` takes an arbitrary subset of $S$ as generators; here that subset is $\iota(K[G])$.

## Sources

- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Subfield](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Field/Subfield/Defs.lean#L132-L134), [Subfield.closure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Field/Subfield/Basic.lean#L294-L297) and [MonoidAlgebra.single_mul_single](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/MonoidAlgebra/Defs.lean#L545-L546).
- [Javier Sánchez, *Free group algebras in Malcev–Neumann skew fields of fractions*, Forum Mathematicum 26 (2014), 443–466, doi:10.1515/form.2011.170 (arXiv:1107.2429v1, Introduction, p. 1, §1, p. 2, and §1.3, p. 4)][sanchez2014freegroupalgebras] (not read; unverified).

[sanchez2014freegroupalgebras]: https://arxiv.org/abs/1107.2429v1
