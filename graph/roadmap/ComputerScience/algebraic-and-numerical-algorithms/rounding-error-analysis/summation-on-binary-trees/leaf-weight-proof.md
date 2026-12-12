# Leaf weights in the proof of the exponential bound

This proof obligation concerns the contribution of one input to a rounded binary summation tree. An expansion should identify the local rounding factors affecting that leaf, including the empty path in a singleton tree, and supply the product estimate needed for the height bound. It must cover nonuniform leaf depths, not just perfect trees.

## Depends on

- [Binary summation tree](summation-tree.md)
- [Relative-error model for a rounded addition](addition-model.md)

## Proof depends on

None.

## Sources

- N. J. Higham, [*The accuracy of floating point summation*](https://nhigham.com/wp-content/uploads/2023/10/high93s.pdf), *SIAM Journal on Scientific Computing* **14** (1993), §2, equation (2.2) for sequential order, and §3, p. 788, the product formula immediately before (3.6) for pairwise summation on $2^r$ inputs.
- M. Lange and S. M. Rump, [*Sharp estimates for perturbation errors in summations*](https://doi.org/10.1090/mcom/3355), *Mathematics of Computation* **88** (2019), §1, comparison of the classical height factor with a linear one.
