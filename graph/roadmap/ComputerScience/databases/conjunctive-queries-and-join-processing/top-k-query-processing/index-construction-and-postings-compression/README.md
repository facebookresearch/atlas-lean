# Index construction and postings compression

Building an inverted index from blocks of documents, and the optimality of Golomb codes for the gaps of its postings lists.

The documents of a [corpus](../boolean-retrieval-and-inverted-indexes/corpus.md) are numbered from $0$, while gap coding works on positive document identifiers; a postings list is gap coded after adding $1$ to each document number, which keeps it strictly increasing and makes its first gap positive. [Gap coding with prefix codes is lossless](../gap-coding-with-prefix-codes-is-lossless.md) states that gap coding with the variable-byte, Elias gamma and Golomb codes is lossless; the codes and their prefix-freeness are pending prerequisites of that page, not yet stated on the graph. When the Elias gamma code gets its page, it should also state the codeword length: the gamma codeword of $x \ge 1$ has $2\lfloor \log_2 x \rfloor + 1$ bits, since it is $2|\mathrm{bin}(x)| - 1$ bits long with $|\mathrm{bin}(x)| = \lceil \log_2(x + 1) \rceil = \lfloor \log_2 x \rfloor + 1$ (Pibiri and Venturini, Section 2.3, p. 7; also Manning, Raghavan and Schütze, Section 5.3 (not read; unverified)).

- [Sorting term–document pairs yields the postings lists](sorting-term-document-pairs-yields-the-postings-lists.md)
- [Single-pass inversion yields the postings lists](single-pass-inversion-yields-the-postings-lists.md)
- [Merging block indexes yields the inverted index](merging-block-indexes-yields-the-inverted-index.md)
- [Optimality of Golomb codes for geometric distributions](optimality-of-golomb-codes-for-geometric-distributions.md)

## Sources

- G. E. Pibiri and R. Venturini, *Techniques for inverted index compression*, ACM Computing Surveys 53(6), Article 125 (2021); locators refer to arXiv:1908.10598v2, Section 2.3, p. 7 (the gamma code of $x$ is the unary code of $|\mathrm{bin}(x)|$ followed by the $|\mathrm{bin}(x)| - 1$ low bits of $\mathrm{bin}(x)$, so it has $2|\mathrm{bin}(x)| - 1$ bits, where $|\mathrm{bin}(x)| = \lceil \log_2(x + 1) \rceil$). <https://arxiv.org/abs/1908.10598v2>
- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, online edition, Section 5.3 (not read; unverified) (variable byte codes, and γ codes of $2\lfloor \log_2 G \rfloor + 1$ bits, which are prefix free). <https://nlp.stanford.edu/IR-book/pdf/irbookonlinereading.pdf>
