# Relative confidence for a single-pass bank

Use positive row and column counts, finite key and seed alphabets, and a probability space with
measurable singleton seeds. The signs for each seed are unbiased and four-wise independent, with
pairwise-independent measurable seeds within each row. For positive accuracy $ε$, use at least
$\lceil16/ε^2\rceil$ columns per row. Suppose each row satisfies the sign and seed assumptions of
`RowLaw` and the row seed vectors are mutually independent. After one pass, the probability of
missing the closed relative-error interval is at most $e^{-9r/32}$. For $0<δ<1$, rounding the row
count up from $(32/9)\ln(1/δ)$ gives failure at most $δ$. These bounds include zero net frequency
and even row counts.

## Sources

- Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §3.6, Problem 3.6(3)–(4), p. 76; the book asks for 1% at 0.99 and logarithmic amplification. These general relative-error constants and signed-stream estimates are derived here.
