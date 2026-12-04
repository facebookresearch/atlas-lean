# The degreewise kernel of a graded module map

For a degree-preserving map $f:M\to N$ of graded left modules over the unital associative graded $R$-algebra $B_*$, set $K_d=\ker(f_d)$ in every integer degree. The restricted homogeneous actions make $K_*$ a graded left $B_*$-module, and the component inclusions define an injective degree-preserving module map $K_*\to M_*$.

## Proof sketch

Each $K_d$ is an $R$-submodule because $f_d$ is linear. If $m\in K_d$ and $b\in B_r$, then $f_{r+d}(bm)=b f_d(m)=0$, so the action restricts to the kernel family. All action laws are inherited through the component inclusions, and each inclusion is injective. This is a construction of the graded kernel, rather than an assumption that an arbitrary ungraded kernel already has a compatible grading.

## Depends on

- [Ordinary linear maps](../../linear-map.md)
- [Ordinary submodules](../../submodule.md)
- [graded module over commutative base](../graded-module-over-commutative-base.md)

## Sources

- Tobias Barthel and Martin Frankland, *Completed power operations for Morava E-theory*, Algebraic & Geometric Topology 15 (2015), 2065–2131 — [published edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Corollary 4.2 and its proof, pp. 2085–2086, uses the reflexive free presentation for arbitrary graded coefficient modules. The complete generic construction and universal-property argument on this page are the explicit algebraic derivation of that input, rather than a claim that the paper prints this broader statement.
- The mathlib Community — [fixed graded-action implementation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/GradedModule.lean), DirectSum.Gmodule and its total-module construction; [fixed finite-support evaluation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean), linearCombination and linearCombination_id_surjective. These native inputs do not alone implement the degree-labelled construction stated here.
