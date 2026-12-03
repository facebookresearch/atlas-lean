# Projective norm from operators in a reflexive space

Let E be Banach over K=R or C. Here reflexivity means that J_E:E→E**, J_E(x)(f)=f(x), is onto over the chosen scalar field; the canonical bidual inclusion is an isometry. If E is reflexive, every algebraic u in E* tensor E satisfies $||u||_pi=sup_{||T||≤1}|tau((identity tensor T)u)|$.

## Proof sketch

The dual of the projective tensor is the bounded bilinear forms on E*×E by Hahn–Banach and the projective universal property. Such a form is a bounded map E→E**; reflexivity identifies it isometrically with a bounded T:E→E. Its pairing with u is the displayed trace.

## Depends on

- [Projective tensor products of Banach spaces](../../../tensor-products/banach-projective-tensor-product.md)
- [Trace on the projective tensor](projective-tensor-trace.md)
- [Reflexive real and complex Banach spaces](../../../duality-and-weak-topologies/weak-topology-and-weak-convergence/reflexive-compactness-and-minimization/reflexive-banach-space.md)

## Proof depends on

- [Hahn–Banach extension with the same norm](../../../duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-norm-preserving-extension.md)
- [Bounded maps on completed projective tensors](bounded-projective-tensor-map.md)

## Sources

- A. Szankowski, B(H) does not have the approximation property, Acta Mathematica147 (1981),89–108 — [source edition](https://doi.org/10.1007/BF02392870), Projective bilinear norm and operator pairing, printed p90.
- P. Enflo, A counterexample to the approximation problem in Banach spaces, Acta Mathematica130 (1973),309–317 — [source edition](https://doi.org/10.1007/BF02392270), Reflexive construction, printed p314.
- The mathlib community, Mathlib at fc4f59e577feb1a4956671bc04ac18aaaf8cd842 — [source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Normed/Module/DoubleDual.lean), NormedSpace.inclusionInDoubleDual and dual_def, lines58–66; inclusionInDoubleDualLi norm isometry for RCLike scalars, lines84–92.
