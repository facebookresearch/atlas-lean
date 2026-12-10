# Only homopolymers are both companions

For a word `f : Fin k → Fin σ` and letters
`a b : Fin σ`, the left companion `Fin.cons a f` equals the right companion `Fin.snoc f b` if and
only if every letter of `f` is `a` and `b = a`, that is, both are the homopolymer $a^{k+1}$.

## Sources

- G. Marçais, D. DeBlasio and C. Kingsford, *Sketching methods with small window guarantee using minimum decycling sets*, arXiv:2311.03592v1 (2023), Section 4.1 (the homopolymers are the only $k$-mers that are both a left and a right companion of the same word).
