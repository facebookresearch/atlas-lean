# Mykkeltveit set

A set `M` of words `Fin w → Fin σ` is a Mykkeltveit set when, writing
`P = mykkeltveitPosition` and `R = rotateLeft`:

* every word `x` with `P x = 0` has exactly one rotation `y ∈ tupleRotationOrbit x` with `y ∈ M`;
* every word `x` with `P x ≠ 0` lies in `M` if and only if `Im P(x) = 0` and `Re P(x) < 0`, or
  `Im P(x) < 0` and `0 < Im P(R(x))`.

## Sources

- H. Zheng, C. Kingsford, G. Marçais, "Lower density selection schemes via small universal hitting sets with short remaining path length", *Journal of Computational Biology* 28(4) (2021) 395–409, Section 3.3, Definition 4 (Mykkeltveit set). https://doi.org/10.1089/cmb.2020.0432
