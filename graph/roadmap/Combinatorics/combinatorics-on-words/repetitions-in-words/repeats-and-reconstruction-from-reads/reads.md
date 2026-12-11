# Read multiset of a collection of words

For a collection `X : Fin M → Fin N → α` and a
read length $L$, `reads L X` is the multiset of the reads of `X`, one element per pair
`(m, i) : Fin M × Fin (N + 1 - L)`. The read of `(m, i)` is the length-$L$ factor
`MetaMathlibExt.Words.factorAt (X m) L i _` of the word `X m` that starts at position `i`, the
map `t ↦ X m (i + t)` on `Fin L`. Positions are 0-based, and the starts are the $N + 1 - L$
positions $i$ with $i + L \le N$; when $L > N$ there is none. So
$\mathcal R(X) = \{x^m_i \cdots x^m_{i+L-1}\}$ counted with multiplicity.

## Sources

- Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*, arXiv:2201.05029 (2022), Section 2.1, equation (2.1) (the reads $x^m_n \cdots x^m_{n+L-1}$, $1 \le n \le N - L + 1$).
