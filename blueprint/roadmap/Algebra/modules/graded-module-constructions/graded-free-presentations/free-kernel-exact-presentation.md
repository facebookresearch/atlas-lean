# An exact presentation by two unrestricted graded free modules

For the canonical surjection $\varepsilon_M:F(I,s)\to M$, let $K_d=\ker((\varepsilon_M)_d)$ and $J=\coprod_d K_d$ with its degree function $t$. Evaluating all homogeneous kernel elements and then including the kernel gives $\tau:F(J,t)\to F(I,s)$. In every degree,

$$
F(J,t)\xrightarrow{\tau}F(I,s)\xrightarrow{\varepsilon_M}M\longrightarrow0
$$

is exact. No injectivity of $\tau$, finite rank, finite presentation or finite-length resolution is asserted.

## Proof sketch

The degreewise-kernel construction supplies $K$ and its graded inclusion. Canonical homogeneous evaluation onto $K$ is surjective in each degree. Therefore the image of the composite $\tau$ equals the kernel of $\varepsilon_M$, while $\varepsilon_M$ itself is surjective. Those are exactly the two asserted exactness conditions. This uses a free cover of the kernel and does not confuse that cover with an embedding.

## Depends on

- [canonical free epimorphism](canonical-free-epimorphism.md)
- [degreewise kernel](degreewise-kernel.md)

## Proof depends on

- [free evaluation universal](free-evaluation-universal.md)

## Sources

- Tobias Barthel and Martin Frankland, *Completed power operations for Morava E-theory*, Algebraic & Geometric Topology 15 (2015), 2065–2131 — [published edition](https://msp.org/agt/2015/15-4/agt-v15-n4-p06-s.pdf), Corollary 4.2 and its proof, pp. 2085–2086, uses the reflexive free presentation for arbitrary graded coefficient modules. The complete generic construction and universal-property argument on this page are the explicit algebraic derivation of that input, rather than a claim that the paper prints this broader statement.
- The mathlib Community — [fixed graded-action implementation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Module/GradedModule.lean), DirectSum.Gmodule and its total-module construction; [fixed finite-support evaluation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean), linearCombination and linearCombination_id_surjective. These native inputs do not alone implement the degree-labelled construction stated here.
