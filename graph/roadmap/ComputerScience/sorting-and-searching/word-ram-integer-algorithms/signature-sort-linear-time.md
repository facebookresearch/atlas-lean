# Andersson–Hagerup–Nilsson–Raman: sorting in linear time with signature sort

Andersson, Hagerup, Nilsson and Raman showed that on a word RAM with words of at least $(\log n)^{2+\varepsilon}$ bits, $n$ integers can be sorted in linear expected time by signature sorting, and in $O(n \log\log n)$ deterministic time for every word length; Han showed later that linear space is enough for the second bound.

**Theorem (Andersson–Hagerup–Nilsson–Raman, 1998).** On a word RAM with $w$-bit words and an instruction set including multiplication: (a) for every fixed $\varepsilon > 0$, if $w \ge (\log n)^{2 + \varepsilon}$, then $n$ integers of $w$ bits can be sorted in $O(n)$ expected time and $O(n)$ space; and (b) for every $w \ge \log_2 n$ and $n \ge 4$, $n$ integers of $w$ bits can be sorted deterministically in $O(n \log \log n)$ time. The source states no space bound for (b); that $O(n)$ space is enough, still deterministically and in this time, is a theorem of Han (2004).

## Expansion

For (a), signature sorting splits each key into $q$ fields and replaces each field by a short hash signature, with signatures long enough to be injective on the fields present with high probability; check this on the original fields, and draw again on a collision. Packed merge sort sorts the short signed keys in linear time with word-level parallelism, and a compressed trie of the signatures locates the fields at which the keys branch. The signatures do not keep the order, so the branches of a node are ordered by the original values of their fields, not by their hash values: a recursion on these branching fields, which have fewer bits than the keys, completes the sort. For (b), combine range reduction with packed sorting. Each round of range reduction halves the key length in linear time, and packed sorting takes linear time once the keys have at most $w/(c \log n \log\log n)$ bits, for a suitable constant $c$, so that many of them fit into one word. Stop also when the keys have $O(\log n)$ bits: then radix sort with digits of $\Theta(\log n)$ bits and $O(n)$ buckets takes linear time. The second stopping rule is needed for short words, where the threshold for packed sorting can be below one bit. The word keeps its $w$ bits while the keys get shorter, so a reduction by a factor $O(\log n \log\log n)$ is always enough, and $O(\log\log n)$ rounds suffice for every $w$.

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
- Y. Han, “Deterministic sorting in $O(n \log\log n)$ time and linear space”, *Journal of Algorithms* 50(1) (2004), 96–105, [doi:10.1016/j.jalgor.2003.09.001](https://doi.org/10.1016/j.jalgor.2003.09.001) (abstract and Section 1, also for the space used by the earlier algorithms).
