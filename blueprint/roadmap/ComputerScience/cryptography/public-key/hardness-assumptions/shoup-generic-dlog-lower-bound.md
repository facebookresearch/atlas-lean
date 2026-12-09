# Shoup Generic Dlog Lower Bound

Shoup's generic discrete-logarithm lower bound, after A. V. Sutherland, *18.783 Elliptic
Curves*, Lecture 11 (MIT, 2013): https://math.mit.edu/classes/18.783/2013/LectureNotes11.pdf.
Theorem 11.1 there gives the strict finite bound, for queries on the input or previously
returned identifiers; §11.1 and Corollaries 11.3–11.5 give the complexity consequence for
success above 1/2 and prime order. The query model on arbitrary words, composite orders and
every positive success threshold are extensions made by this statement.

For a finite cyclic group of order `N`, `p` its largest prime divisor, independent uniform
injective `n`-bit encodings, and independent random coins, an algorithm making at
most `m - 4⌈log₂ N⌉` oracle calls succeeds with probability strictly less than `m²/(2p)`.
The budget comparison is in `ℤ`, so a negative budget admits no program.

The second conjunct states the constant-success consequence for families: as the largest
prime divisor tends to infinity, `sqrt p = O(q)`, equivalently `q = Ω(sqrt p)`.
The encoding lengths are `O(log N)`. The law of the coins is arbitrary; in particular it
includes uniform random bits. Nonempty encoding spaces ensure the random injection exists.
Generation and cardinality make success in `dlogGame` equivalent to recovering the exponent.
