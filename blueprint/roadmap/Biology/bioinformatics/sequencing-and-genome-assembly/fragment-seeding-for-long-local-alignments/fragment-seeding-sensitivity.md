# Fragment-seeding sensitivity

Let `2 ≤ l₀ ≤ L`, let the window `Q[a..a + L - 1]` lie in
`Q` (`a + L ≤ |Q|`), let an alignment `A` align it to a substring `Y` of `R`, and let the
fragments of length `l₀ / 2` inside the window be reported independently, fragment `t` by the
measurable event `E t` of probability `p`. Then the number `N` of these fragments satisfies
`1 ≤ m ≤ N` for `m = ⌊(L - l₀ / 2 + 1) / (l₀ / 2)⌋`; each of them has length `l₀ / 2` and aligns
end to end, by a block of consecutive columns of `A`, to an infix of `Y`, hence to a substring of
`R`; and the probability that at least one of them is reported is
`1 - (1 - p) ^ N ≥ 1 - (1 - p) ^ m`. Here `l₀ / 2` is the integer division `⌊l₀ / 2⌋`.

## Sources

- C. Jain, S. Koren, A. Dilthey, A. M. Phillippy and S. Aluru, "A fast adaptive algorithm for computing whole-genome homology maps", Bioinformatics 34(17) (2018), i748–i756, Section 2.1.1 and Fig. 1, <https://doi.org/10.1093/bioinformatics/bty597>.
