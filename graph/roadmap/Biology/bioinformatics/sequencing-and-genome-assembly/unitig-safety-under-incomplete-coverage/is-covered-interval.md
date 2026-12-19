# Interval covered by overlapping reads

For a finite set `R` of read intervals, the interval
`I = [a, b)` is covered when there is a chain `r¹, …, rᵗ` (`t ≥ 1`) of reads of `R`, each following
the previous one (`ReadLink k`), such that `a` is the start of `r¹` and `b` is the end of `rᵗ`.

## Sources

- A. Rahman and P. Medvedev, "Assembler artifacts include misassembly because of unsafe unitigs and underassembly because of bidirected graphs", Genome Research 32(9) (2022) 1746–1753, doi:10.1101/gr.276601.122, Methods (Safety of unitigs: sequenced read intervals and sequenced intervals).
