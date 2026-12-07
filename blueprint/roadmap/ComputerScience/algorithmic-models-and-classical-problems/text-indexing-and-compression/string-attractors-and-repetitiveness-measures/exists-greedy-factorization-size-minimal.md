# Size of the greedy LZ77 factorization

Every finite text has a greedy factorization.
Its number of phrases, denoted `z(T)`, is the same for every greedy factorization and is
at most the number of phrases in every factorization into single symbols or phrases with
earlier occurrences. Starts are zero-based, and source occurrences may overlap their phrases.
The empty text is included; no finiteness assumption on the alphabet is needed.

## Sources

- Abraham Lempel and Jacob Ziv, "On the Complexity of Finite Sequences", IEEE Transactions on Information Theory 22(1) (1976); Dominik Kempa and Nicola Prezza, "At the Roots of Dictionary Compression: String Attractors", STOC (2018), arXiv:1710.10964. The overlap-permitted convention here is that of the ATLAS page "Size z of the greedy LZ77 factorization"; Kempa and Prezza use nonoverlapping sources.
