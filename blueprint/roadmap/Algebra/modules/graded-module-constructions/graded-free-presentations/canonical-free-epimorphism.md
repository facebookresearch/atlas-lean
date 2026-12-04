# Canonical homogeneous evaluation is surjective

Let $M$ be any graded left module over $B_*$ as above. Put $I(M)=\coprod_{d\in\mathbb Z}M_d$, with degree $s(d,m)=d$. The universal evaluation $\varepsilon_M:F(I(M),s)\to M$ sending $e_{(d,m)}$ to $m$ is surjective in every degree. This covers all modules, with arbitrary homogeneous generator cardinalities, including the zero module.

## Proof sketch

The universal evaluation construction gives the degree-preserving module map. For each $m\in M_d$, the single generator $e_{(d,m)}$ is a preimage in degree $d$. This proves componentwise surjectivity without choosing a finite basis or an ordinary ungraded presentation. Taking all homogeneous elements also includes the zero element harmlessly.

## Depends on

- [free evaluation universal](free-evaluation-universal.md)
- [graded module over commutative base](../graded-module-over-commutative-base.md)

## Proof depends on

- [universal free module surjection](../../free-module-evaluation/universal-free-module-surjection.md)

## Sources

- Tobias Barthel and Martin Frankland, *Completed power operations for Morava E-theory*, Algebraic & Geometric Topology 15 (2015), 2065–2131 — [published edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Corollary 4.2 and its proof, pp. 2085–2086, uses the reflexive free presentation for arbitrary graded coefficient modules. The complete generic construction and universal-property argument on this page are the explicit algebraic derivation of that input, rather than a claim that the paper prints this broader statement.
- The mathlib Community — [fixed graded-action implementation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/GradedModule.lean), DirectSum.Gmodule and its total-module construction; [fixed finite-support evaluation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean), linearCombination and linearCombination_id_surjective. These native inputs do not alone implement the degree-labelled construction stated here.
