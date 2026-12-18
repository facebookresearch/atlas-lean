# Bit encoding of superstring instances and output words

A symbol is an arbitrary finite list of bits, a word is a finite list of symbols and an instance is a finite list of words. Each list may be empty, and entries may repeat.

Write $L_e$ for the list encoding that places a $0$ before each entry encoded by $e$, in order, and a final $1$ after the list. Let $B(b)$ be the one-bit string consisting of the bit $b$. Define the symbol, word and instance encoders respectively by

$$
E_{\mathrm{symbol}} = L_B, \qquad
E_{\mathrm{word}} = L_{E_{\mathrm{symbol}}}, \qquad
E_{\mathrm{instance}} = L_{E_{\mathrm{word}}}.
$$

For a function $f$ from instances to words, the input on an instance $S$ is $E_{\mathrm{instance}}(S)$ and the required output is $E_{\mathrm{word}}(f(S))$.

## Depends on

- [Bit encoding of a list with element and end markers](list-bit-markers.md)

## Proof depends on

None.

## Sources

- [*Superstring.lean*, `Symbol` through `encodeInstance`, lines 7 to 18](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Superstring.lean#L7-L18).
- [*Superstring.lean*, `HasPolynomialImplementation`, lines 30 to 32](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/Superstring.lean#L30-L32).
