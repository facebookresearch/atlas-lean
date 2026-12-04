# The universal evaluation map of a graded free module

In the same general graded-algebra context, for every graded left $B_*$-module $M$ there is a bijection between degree-preserving $B_*$-linear maps $F(I,s)\to M$ and families $(m_i)$ with $m_i\in M_{s(i)}$. The map corresponding to a family evaluates a finite degree-$d$ coefficient vector $(b_i)$ as $\sum_i b_i m_i$. This describes the map on every degree and requires no finite-generation hypothesis.

## Proof sketch

Every summand $b_i m_i$ has degree $d$, so the finite sum defines an $R$-linear component map. Associativity of the homogeneous action makes it $B_*$-linear. It sends $e_i$ to $m_i$. Conversely any such map must send a coefficient multiple of $e_i$ to the same coefficient multiple of its image; finite-sum additivity determines the whole map. These two constructions are inverse. The ordinary finite-support native evaluation is the ungraded counterpart, while this argument explicitly checks all degrees.

## Depends on

- [free degree family](free-degree-family.md)
- [graded module over commutative base](../graded-module-over-commutative-base.md)

## Proof depends on

- [linear combination](../../free-module-evaluation/linear-combination.md)

## Sources

- Tobias Barthel and Martin Frankland, *Completed power operations for Morava E-theory*, Algebraic & Geometric Topology 15 (2015), 2065–2131 — [published edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Corollary 4.2 and its proof, pp. 2085–2086, uses the reflexive free presentation for arbitrary graded coefficient modules. The complete generic construction and universal-property argument on this page are the explicit algebraic derivation of that input, rather than a claim that the paper prints this broader statement.
- The mathlib Community — [fixed graded-action implementation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/GradedModule.lean), DirectSum.Gmodule and its total-module construction; [fixed finite-support evaluation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean), linearCombination and linearCombination_id_surjective. These native inputs do not alone implement the degree-labelled construction stated here.
