# SUBSET SUM reduces to two-state, two-sample PPMDP

There is a polynomial-time many-one
reduction from SUBSET SUM (`Cslib.Complexity.Karp.subsetSumDec`: some sublist of the listed
natural numbers sums to the target) to `twoStateTwoSampleDec`, preserving the answer on every
bitstring, malformed encodings included.

## Sources

- arXiv:1604.02605, Theorem 3 (hardness by reduction from SUBSET SUM: Supplementary Section A.4).
