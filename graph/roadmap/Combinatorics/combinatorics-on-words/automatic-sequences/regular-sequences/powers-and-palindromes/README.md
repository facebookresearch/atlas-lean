# Powers and palindromes in $k$-regular sequences

Can an algorithm tell whether a sequence ever repeats a block twice in a row, or whether a block of at least two terms reads the same backwards? For a [$k$-automatic sequence](../../automatic-sequences/is-kautomatic.md), both questions are decidable, as is the corresponding question for higher integer powers. For a [$k$-regular sequence](../is-kregular-sequence.md) over $\mathbb Z$, neither is decidable, even with the base $k\ge2$ fixed.

## The two decision problems

- [Integer powers and squares in a sequence](power-factor.md)
- [Palindromic factors of a sequence](palindromic-factor.md)
- [Theorem M: undecidability of integer powers, including squares](power-undecidability.md)
- [Theorem N: undecidability of nontrivial palindromes](palindrome-undecidability.md)

## How a zero produces a pattern

The reductions build a nondecreasing sequence. Without a zero in the input, every step is strictly increasing. A zero instead produces a long enough run of equal values to witness the pattern being tested.

- [Effective operations on regular sequences](effective-sequence-operations.md)
- [Encoding a polynomial zero by digit counts: sequence (4.1)](digit-count-encoding.md)
- [Undecidability of a zero term](zero-term-problem.md)
- [From a zero term to a constant run](zero-to-constant-run.md)

## Sources

- Daniel Krenn and Jeffrey Shallit, [*Decidability and $k$-regular sequences*](https://doi.org/10.1016/j.tcs.2022.01.018), *Theoretical Computer Science* 907 (2022), 34–44. Numbering follows [arXiv:2005.09507v3](https://arxiv.org/abs/2005.09507v3), §§1.3–1.5, 4 and 5.
