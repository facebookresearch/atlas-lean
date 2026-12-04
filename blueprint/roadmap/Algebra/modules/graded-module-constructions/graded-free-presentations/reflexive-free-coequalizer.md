# Every graded module has an explicit reflexive free presentation

With the preceding exact presentation, define maps from $F(I,s)\oplus F(J,t)$ to $F(I,s)$ by $d_0(x,y)=x$ and $d_1(x,y)=x+\tau(y)$. Their common section is $x\mapsto(x,0)$. Both source and target are graded free modules, with the source free on the disjoint union of the degree-labelled generator sets. The map $\varepsilon_M$ is their coequalizer in the ordinary category of degree-preserving graded $B_*$-module maps. Thus every graded module is a reflexive coequalizer of unrestricted graded free modules.

## Proof sketch

A module map $a:F(I,s)\to P$ coequalizes the two arrows exactly when it kills the image of $\tau$, hence exactly when it kills the degreewise kernel of $\varepsilon_M$. Define the descended map in degree $d$ by $m\mapsto a(e_{(d,m)})$. The differences of generators for addition, scalar action and the zero element lie in that kernel; since $a$ kills them, the descended map is linear and commutes with every homogeneous $B_*$-action. It composes with $\varepsilon_M$ to $a$ because every free element is a finite sum of generator multiples. Surjectivity of $\varepsilon_M$ gives uniqueness. Finally finite-support vectors over a disjoint union are precisely pairs of finite-support vectors, proving the source is free, and the displayed section is a common section. Neither diagram arrow is treated as an additive approximation to a nonlinear power functor.

## Depends on

- [free kernel exact presentation](free-kernel-exact-presentation.md)
- [free degree family](free-degree-family.md)

## Proof depends on

- [free evaluation universal](free-evaluation-universal.md)

## Sources

- Tobias Barthel and Martin Frankland, *Completed power operations for Morava E-theory*, Algebraic & Geometric Topology 15 (2015), 2065–2131 — [published edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Corollary 4.2 and its proof, pp. 2085–2086, uses the reflexive free presentation for arbitrary graded coefficient modules. The complete generic construction and universal-property argument on this page are the explicit algebraic derivation of that input, rather than a claim that the paper prints this broader statement.
- The mathlib Community — [fixed graded-action implementation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/GradedModule.lean), DirectSum.Gmodule and its total-module construction; [fixed finite-support evaluation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean), linearCombination and linearCombination_id_surjective. These native inputs do not alone implement the degree-labelled construction stated here.
