# Distinct factors determine a collection from its reads

Let `X : Fin M → Fin N → α` be a
collection of $M$ words of length $N$ and let $L$ be a read length with $1 \le L \le N$. If the
length-$(L-1)$ factors of `X` are distinct (no two different occurrences carry the same factor),
then `X` is identifiable from its length-$L$ reads: every collection with the same read multiset
is `X ∘ σ` for a permutation `σ`.

## Sources

- Marlee Herring, *A probabilistic analysis of shotgun sequencing for metagenomics*, arXiv:2201.05029 (2022), Lemma 3.1.
