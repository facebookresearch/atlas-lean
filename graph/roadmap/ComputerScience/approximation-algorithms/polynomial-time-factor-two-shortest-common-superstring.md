# Polynomial-time factor-two approximation for shortest common superstring

A symbol is a finite bit string, a word is a finite list of symbols, and the input $S$ is a finite list of words. Let $\mathrm{opt}(S)$ be the least symbol length of a word containing each member of $S$ as a contiguous substring. There is one deterministic function $f$ such that for every $S$, $f(S)$ contains every input word as a contiguous substring and its symbol length is at most $2\mathrm{opt}(S)$. Empty words count as substrings and neither distinctness nor a substring-free promise is assumed.

The function has a deterministic finite-stack implementation with each stack alphabet finite, in time polynomial in the encoded input bit length. At each list layer (bits in a symbol, symbols in a word, and words in an instance), the encoding prefixes each element's code by a zero and ends the list with a one; an atomic Boolean is encoded by itself. The output uses the word encoding. The ratio is measured in symbols, not encoded bits.

## Depends on

- [Common superstrings](../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/is-superstring.md)
- [Minimum length in symbols](../string-algorithms/shortest-common-superstring/shortest-superstring-greedy/opt-length.md)
- [Bit encoding of superstring instances and output words](superstring-bit-encoding.md)
- [Finite-alphabet TM2 with binary input and output](../../TheoryOfComputation/turing-machines/multi-tape-and-multi-stack/finite-alphabet-tm2-binary-abi.md)

## Proof depends on

- [Equivalence of contiguous containment and a match at some offset](../string-algorithms/string-matching-problem/exists-match-at-iff-is-infix.md)
- A factor-two construction with an unrestricted optimum comparison, and a bit-length implementation of all string operations on nested encodings.

## Expansion

This result does not assert that greedy maximal-overlap merging achieves factor two.

- Construct a deterministic function $f$ that covers every input word and prove the bound $|f(S)| \le 2\mathrm{opt}(S)$ in symbols for every instance $S$.
- Compile that same function to a machine with finite stack alphabets and bound its running time by a polynomial in the encoded input length, including the cost of processing symbols of unbounded bit length.

## Sources

- OpenAI, [Superstring.lean, definitions and `main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Superstring.lean#L7-L39).
