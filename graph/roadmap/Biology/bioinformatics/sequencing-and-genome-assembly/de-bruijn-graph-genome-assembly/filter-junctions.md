# TwoPaCo's Filter-Junctions

For a finite alphabet, a finite set `S` of strings, `k : ℕ`,
answers `ans v x` to the queries at each vertex `v` (`x = Sum.inl c` asks whether `c :: v` is
stored, `x = Sum.inr c` whether `v ++ [c]` is) and a finite set `C` of candidate positions, the
positions `(s, i)` of `C` whose `k`-mer `v = (s.drop i).take k` stays marked: `v` is a sentinel
(the first or the last `k`-mer of a string of `S`), or the number of letters `c` answered `true`
on the incoming side, or on the outgoing side, differs from `1`. The first pass runs it on all
positions with a Bloom filter's answers, the second pass on the output of the first with an exact
table's.

## Sources

- I. Minkin, S. Pham and P. Medvedev, *TwoPaCo: an efficient algorithm to build the compacted de Bruijn graph from many complete genomes*, Bioinformatics 33(24) (2017) 4024–4032, arXiv:1602.05856, Section 4, Algorithms 1 and 2 (the set data structure there is given here by its answers to the queries).
