# N&C Problem 7.1 (Efficient temporal labeling), affirmative answer with the efficiency bound

For `n ≥ 2` there is an `𝔽₂`-linear permutation `L` of `GF(2ⁿ)`, a basis `b` of `GF(2ⁿ)` over `𝔽₂`
(indexed by `Fin n`, since `GF(2ⁿ)` is `n`-dimensional), and a list `T` of transvections with

* `L` **fixes `0`** and **cyclically permutes the `2ⁿ − 1` non-zero elements** (`IsCycle`,
  transitive on the non-zeros), and
* the matrix of `L` in the basis `b` equal to the product of the transvections in `T`, with
  `T.length ≤ 2n²`.

## Sources

- Nielsen and Chuang, *Quantum Computation and Quantum Information*, Problem 7.1; formalized by Axiomatic AI as `GaloisField.exists_linear_isCycle_perm_transvecCount` in `AxQM/ToMathlib/FieldTheory/Finite/GeneratorMulPermutation.lean` (Axiomatic-AI/AxQM, branch `independent`, 2ccf167; difficulty band moderate).
