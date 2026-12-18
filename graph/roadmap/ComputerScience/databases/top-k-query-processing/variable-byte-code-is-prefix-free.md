# The variable byte code is prefix-free

The [variable byte code](variable-byte-code.md), as a code on the integers $n \ge 0$ whose codewords are read as bit strings, is
[prefix-free](../../../InformationTheory/source-coding/prefix-codes/is-prefix-free.md): for integers $n \ne n'$, the codeword of $n$ is not a prefix of the codeword of $n'$.

## Depends on

- [Variable byte code](variable-byte-code.md)
- [Prefix-free code](../../../InformationTheory/source-coding/prefix-codes/is-prefix-free.md)

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press, 2008, online edition, Section 5.3.1 (a variable byte codeword is read as a run of bytes with continuation bit 0 ended by the first byte with continuation bit 1, so the decoder finds where each codeword ends). <https://nlp.stanford.edu/IR-book/html/htmledition/variable-byte-codes-1.html>
