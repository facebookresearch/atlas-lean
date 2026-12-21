# Packed memory arrays

Let $s,h$ be natural numbers and let $\alpha$ be a linearly ordered type. A *packed memory array* has $s\,2^h$ slots. Each slot is empty or holds one element of $\alpha$. Reading the occupied slots from left to right must give a nondecreasing list; repetitions are allowed. Its length $N$ counts elements, not slots.

The slots are numbered from zero. For a natural number $j<2^h$, segment $j$ consists of the slots whose indices $p$ satisfy $js\le p<(j+1)s$. When $s=0$ all segments are empty. There is no requirement on the number or spacing of gaps in an individual array.

## Remarks

Other pages give the remaining definitions:

- [Size bounds for packed memory arrays](packed-array-operations/size-bounds.md)
- [Windows in a packed memory array](packed-array-operations/windows.md)
- [Lower density threshold in a packed memory array](packed-array-operations/lower-threshold.md)
- [Upper density threshold in a packed memory array](packed-array-operations/upper-threshold.md)
- [Density test for a packed memory array window](packed-array-operations/density-test.md)
- [Insertion into a packed memory array](packed-array-operations/insertion.md)

## Sources

- Michael A. Bender, Erik D. Demaine and Martín Farach-Colton, [*Cache-Oblivious B-Trees*](https://erikdemaine.org/papers/CacheObliviousBTrees_SICOMP/paper.pdf), SIAM Journal on Computing 35(2) (2005), §2.3, p. 8 of the authors' copy, for ordered storage with gaps and a power of two segments. Equal segment lengths and the non-strict ordering are conventions of this definition. FOCS (2000) version (not read; unverified).
- Bender, Demaine and Farach-Colton, §2.3, pp. 8–9 of that copy, credit the earlier ordered storage scheme to Alon Itai, Alan G. Konheim and Michael Rodeh, *A Sparse Table Implementation of Priority Queues*, ICALP (1981) (not read; unverified).
