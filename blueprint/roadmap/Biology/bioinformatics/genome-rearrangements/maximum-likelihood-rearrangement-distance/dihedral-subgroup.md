# Dihedral group of a circular genome

`dihedralSubgroup N` is the subgroup `D_N` of the
permutations of the positions `ZMod N` of a circular genome formed by the rotations `x ↦ x + i`
and the reflections `x ↦ -i - x`, `i : ZMod N`: the image of `DihedralGroup N`, with `r i` acting
as the rotation by `i` and `sr i` as the reflection `x ↦ -i - x` (`Equiv.subLeft (-i)`).

## Sources

- S. Serdoz, A. Egri-Nagy, J. Sumner, B. R. Holland, P. D. Jarvis, M. M. Tanaka and A. R. Francis, "Maximum likelihood estimates of pairwise rearrangement distances", Journal of Theoretical Biology 423 (2017), 31–40, doi:10.1016/j.jtbi.2017.04.015; arXiv:1602.03962v3, Section 2.1.
