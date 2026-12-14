# Andersson–Hagerup–Nilsson–Raman: sorting in linear time with signature sort

Andersson, Hagerup, Nilsson and Raman showed that on a word RAM with words of at least $(\log n)^{2+\varepsilon}$ bits, $n$ integers can be sorted in linear expected time by signature sorting, and in $O(n \log\log n)$ deterministic time for every word length.

**Theorem (Andersson–Hagerup–Nilsson–Raman, 1998).** On a word RAM with $w$-bit words and an instruction set including multiplication: (a) for every fixed $\varepsilon > 0$, if $w \ge (\log n)^{2 + \varepsilon}$, then $n$ integers of $w$ bits can be sorted in $O(n)$ expected time and $O(n)$ space; and (b) for every $w \ge \log_2 n$ and $n \ge 4$, $n$ integers of $w$ bits can be sorted deterministically in $O(n \log \log n)$ time and $O(n)$ space.

## Expansion

For (a), signature sorting splits each key into $q$ fields and replaces each field by a short hash signature, chosen injective on the fields present with high probability; packed merge sort sorts the short signed keys in linear time with word-level parallelism, a compressed trie of the signatures identifies, for each key, the first field at which it branches, and a recursion on these branching fields with fewer bits completes the sort. For (b), exponential range reduction combined with packed sorting reduces the key length by repeated halving, each halving costing linear time, for $O(\log\log n)$ rounds.

Key unstated prerequisites needed before this node is ready for formalization:

- The word-RAM model with multiplication and word-level parallelism.
- Packed merging of many short keys per word.
- Universal hashing for signatures and compressed tries, and range reduction by halving key lengths.

## Depends on

- [Randomized word RAM](randomized-word-ram.md)
- [The word-RAM model](../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

- [Randomized word RAM](randomized-word-ram.md)
- [The word-RAM model](../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)
- [Correctness of radix sort](../radix-sort/radix-sort-correct.md)

## Sources

- A. Andersson, T. Hagerup, S. Nilsson and R. Raman, “Sorting in Linear Time?”, *Journal of Computer and System Sciences* 57(1) (1998), 74–93, [doi:10.1006/jcss.1998.1580](https://doi.org/10.1006/jcss.1998.1580) (main theorems, stated in Section 1).
