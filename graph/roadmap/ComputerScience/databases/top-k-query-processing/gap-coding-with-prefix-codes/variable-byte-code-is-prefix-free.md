# Variable-byte code is prefix-free and self-delimiting

Let $\mathrm{vbEncode}$ and $\mathrm{vbDecodeOne}$ be the single-integer encoder and decoder of the [variable-byte code](variable-byte-code.md) over the byte alphabet $\mathcal{B} = \{0, \dots, 255\}$, with $\cdot$ denoting concatenation.

1. For every positive integer $x \ge 1$, the codeword $\mathrm{vbEncode}(x)$ is nonempty (it has length at least $1$ byte).
2. For every positive integer $x \ge 1$ and every byte list $t \in \mathcal{B}^*$,

    $$
    \mathrm{vbDecodeOne}(\mathrm{vbEncode}(x) \cdot t) = \mathrm{some}(x, t).
    $$

3. The map $\mathrm{vbEncode}$ is a [prefix-free code](../../../../InformationTheory/source-coding/prefix-codes/is-prefix-free.md) on the positive integers, and its image $\{\mathrm{vbEncode}(x) : x \ge 1\} \subseteq \mathcal{B}^*$ is a prefix-free set of nonempty byte lists.

## Depends on

- [Variable-byte code](variable-byte-code.md)
- [Prefix-free code](../../../../InformationTheory/source-coding/prefix-codes/is-prefix-free.md)

## Sources

- C. D. Manning, P. Raghavan and H. Schütze, *Introduction to Information Retrieval*, Cambridge University Press (2008; online edition of 1 April 2009), Section 5.3.1, Figure 5.8 and Table 5.4, pp. 96–98.
