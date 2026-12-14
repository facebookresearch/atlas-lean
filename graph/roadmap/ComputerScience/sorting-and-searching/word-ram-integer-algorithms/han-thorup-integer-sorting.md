# Han–Thorup: integer sorting in $O(n\sqrt{\log\log n})$ expected time

Han and Thorup showed that $n$ integers can be sorted on a randomized word RAM in expected time $O(n\sqrt{\log\log n})$ and linear space, for every word length $w \ge \log_2 n$.

**Theorem (Han–Thorup, 2002).** Consider a randomized word RAM with $w$-bit words, $w \ge \log_2 n$, whose unit-time instructions are addition, subtraction, multiplication, bitwise Boolean operations and shifts on words, comparisons, indirect addressing and drawing a uniformly random word. There is a randomized algorithm that sorts every input of $n \ge 4$ integers, each in $\{0, \dots, 2^{w} - 1\}$, always correctly, in

$$
O\bigl(n \sqrt{\log \log n}\bigr)
$$

expected time (over its random choices, for every input) using $O(n)$ words of space.

## Expansion

The algorithm combines two ingredients. When words are long compared with $\log n$, signature sorting (linked) reduces the sorting of $w$-bit keys to the sorting of keys of much shorter length by hashing fixed-length fields of the keys to short signatures that are injective on the fields present with high probability, checking for collisions and retrying as needed. Use original branching fields to recover order rather than ordering by hash value; the packed sorting of short keys uses word-level parallelism. For the remaining regime, a recursive splitting procedure chooses a random sample of splitters, distributes the keys into the resulting buckets in batches using packed operations on many short keys per word, and recurses inside the buckets. Each level either reduces the key length or the number of keys per bucket, and balancing the two kinds of progress gives $O(\sqrt{\log \log n})$ levels of linear expected work. A consequence for priority queues through Thorup's equivalence between priority queues and sorting is discussed in the source; it is not stated on this page.

Key unstated prerequisites needed before this node is ready for formalization:

- The randomized word-RAM model with multiplication, and packed operations on many short keys stored in one word.
- Signature sorting: reduction of long keys to short signatures preserving the order information needed for sorting.
- Random-sample splitting and batched bucket distribution with linear expected work per level.

## Depends on

- [Randomized word RAM](randomized-word-ram.md)
- [The word-RAM model](../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)

## Proof depends on

- [Randomized word RAM](randomized-word-ram.md)
- [The word-RAM model](../../../TheoryOfComputation/fine-grained-complexity/fine-grained-hypotheses/the-word-ram-model.md)
- [Andersson–Hagerup–Nilsson–Raman: sorting in linear time with signature sort](signature-sort-linear-time.md)
- [Radix sorting with multiplicity extraction in linear time](radix-sort-with-multiplicities.md)

## Sources

- Y. Han and M. Thorup, “Integer sorting in $O(n\sqrt{\log\log n})$ expected time and linear space”, *Proceedings of the 43rd Annual IEEE Symposium on Foundations of Computer Science (FOCS 2002)* (2002), 135–144, [doi:10.1109/sfcs.2002.1181890](https://doi.org/10.1109/sfcs.2002.1181890) (main theorem, stated in Section 1).
