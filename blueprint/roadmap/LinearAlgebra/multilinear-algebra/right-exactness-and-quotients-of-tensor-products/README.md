# Right exactness and quotients of tensor products

Let \(R\) be a commutative ring and \(M\xrightarrow{f}N\xrightarrow{g}P\) a pair of \(R\)-module maps with \(\operatorname{im}f=\ker g\) and \(g\) surjective. For every \(R\)-module \(Q\), the pair \(M\otimes_R Q\xrightarrow{f\otimes1_Q}N\otimes_R Q\xrightarrow{g\otimes1_Q}P\otimes_R Q\) is exact at \(N\otimes_R Q\). No flatness hypothesis on \(Q\) is required.

## Idea

An exact pair ending in a surjection presents the last module as a cokernel. Tensoring preserves this cokernel, so the tensored image is the next kernel. Surjectivity of the final map after tensoring also holds for semimodules over a commutative semiring.

## Statements

- [Tensoring on the right preserves a right-exact pair](tensor-preserves-right-exact-pairs.md)
- [Tensoring on the right preserves surjections](right-tensor-preserves-surjections.md) This supplies surjectivity of the last arrow, separately from exactness at the middle.
