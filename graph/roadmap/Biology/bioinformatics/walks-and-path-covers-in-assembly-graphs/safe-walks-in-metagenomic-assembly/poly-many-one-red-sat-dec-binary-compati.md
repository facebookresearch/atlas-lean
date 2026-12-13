# SAT reduces to binary compatibility

**SAT reduces to binary compatibility** (Theorem 2, hardness). There is a polynomial-time
many-one reduction (`Cslib.Complexity.PolyManyOneRed`) from SAT (`Cslib.CookLevin.satDec`) to
`compatibilityDec Bool`.

## Sources

- R. Dondi, G. Mauri and I. Zoppis, "Complexity issues of string to graph approximate matching", arXiv:2001.01961 (2020), Section 3.2, Lemma 2 and Theorem 2 (by reduction from h-Path).
