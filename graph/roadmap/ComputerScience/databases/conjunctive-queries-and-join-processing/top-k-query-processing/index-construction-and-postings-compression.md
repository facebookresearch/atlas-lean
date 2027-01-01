# Index construction and postings compression

This node collects correctness of inverted-index construction and of the standard postings-list
compression codes.

## Expansion

1. **Construction.** Prove that blocked sort-based indexing (BSBI), single-pass in-memory indexing (SPIMI), and multiway-merge construction each produce the inverted index of the linked definition. Correctness of merging postings lists remains a separate prerequisite; strict ordering of the lists does not establish merge correctness.
2. **Gap transform.** For a finite strictly increasing list of positive integer document identifiers, prove that every gap is positive and that the prefix sums recover the original list. The strict-order lemma supplies the ordering hypothesis for postings lists whose identifiers are positive.
3. **Prefix codes.** Prove prefix-freeness on the positive integers and unique decoding of finite concatenations for variable-byte, Elias gamma, and Golomb codes with integer parameter $b\ge 1$, including the Rice specialization. Prove that the Elias gamma codeword for each positive integer $x$ has $2\lfloor\log_2 x\rfloor+1$ bits.
4. **Optimality.** For $\Pr(X=x)=p(1-p)^{x-1}$ on positive integers $x$ with $0<p<1$, establish the Gallager–Van Voorhis result that the Golomb code with parameter $b=\lceil\log(2-p)/(-\log(1-p))\rceil$ minimizes expected codeword length in bits among all binary prefix codes on the positive integers. Other parameters need not minimize that length.

## Depends on

- [Prefix-free code](../../../../InformationTheory/source-coding/prefix-codes/is-prefix-free.md)
- [Inverted index](boolean-retrieval-and-inverted-indexes/build-index.md)
- [d-gap and prefix-sum transforms](gap-coding-with-prefix-codes/d-gaps-and-prefix-sums.md)
- [Elias gamma code](gap-coding-with-prefix-codes/elias-gamma-code.md)

## Proof depends on

- [Postings are strictly increasing](boolean-retrieval-and-inverted-indexes/postings-pairwise-lt.md)

## Sources

- Inverted Files for Text Search Engines (Zobel, Moffat), ACM Computing Surveys 2006 — ACM Computing Surveys 38(2) 2006, Section 5 (index construction) and Section 8 (efficient index representations, pp. 19–21: d-gaps, unary, Elias gamma and delta, bytewise, Golomb and Rice codes, and the minimum-redundancy parameter for geometric distributions, credited to Gallager and Van Voorhis). <http://people.eng.unimelb.edu.au/jzobel/fulltext/compsurv06.pdf>
- Introduction to Information Retrieval (Manning, Raghavan, Schutze) — Cambridge University Press 2008; authors' online edition, Section 4.2 (blocked sort-based indexing and merging of blocks), Section 4.3 (single-pass in-memory indexing), Section 5.3 (variable byte codes, and γ codes of $2\lfloor \log_2 G \rfloor + 1$ bits, which are prefix free). <https://nlp.stanford.edu/IR-book/pdf/irbookonlinereading.pdf>
