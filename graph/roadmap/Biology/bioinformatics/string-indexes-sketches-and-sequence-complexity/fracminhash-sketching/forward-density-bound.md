# Value of the forward-scheme density bound

For `w k : ℕ`, this is the real number

`(3/2 + max(0, ⌊(k - w)/w⌋) + 1/(2w)) / (w + k)`,

where `⌊(k - w)/w⌋` is the floor of the real quotient. At `w = 0`, Lean's convention `x / 0 = 0`
makes `(k - w)/w` and `1/(2w)` equal to `0`.

## Sources

- G. Marçais, D. DeBlasio, C. Kingsford, "Asymptotically optimal minimizers schemes", *Bioinformatics* 34(13) (2018) i13–i22, Section 2.2.3, Theorem 3. https://doi.org/10.1093/bioinformatics/bty258
