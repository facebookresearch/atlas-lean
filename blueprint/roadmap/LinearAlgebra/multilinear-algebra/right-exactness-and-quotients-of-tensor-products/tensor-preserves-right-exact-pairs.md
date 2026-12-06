# Tensoring on the right preserves a right-exact pair

Let \(R\) be a commutative ring and \(M\xrightarrow{f}N\xrightarrow{g}P\) a pair of \(R\)-module maps with \(\operatorname{im}f=\ker g\) and \(g\) surjective. For every \(R\)-module \(Q\), the pair \(M\otimes_R Q\xrightarrow{f\otimes1_Q}N\otimes_R Q\xrightarrow{g\otimes1_Q}P\otimes_R Q\) is exact at \(N\otimes_R Q\). No flatness hypothesis on \(Q\) is required.

## Sources

- The mathlib Community, *mathlib4* at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [rTensor_exact](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/LinearAlgebra/TensorProduct/RightExactness.lean#L394).
