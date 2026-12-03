# Recursive Circuit

The `k`-fold block recursion of a fixed trilinear decomposition: encode the
two `q^(k+1)`-block matrices per term, run `terms.length` copies of the level-`k`
circuit in parallel, and decode. At level 0 it is the one-gate outer-product
circuit. Correctness is the companion theorem `recursiveCircuit_isMatrixMultiplication`
(companion stage).
