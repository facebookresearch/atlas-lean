# Hashed van Emde Boas trees in O(n log w) space

This page is about a variant of the recursive van Emde Boas tree. The variant keeps each tree's clusters in a hash table and leaves out the empty ones. The page asks how much space the variant uses for a stored set of a given size, and how long its operations take.

Work in the *word-RAM model*: memory consists of $w$-bit words, and arithmetic and bitwise operations on a word take constant time; all time and space bounds below are in this model, and a hash-table lookup takes expected constant time. Fix the universe $U = \{0, \dots, u - 1\}$ of $w$-bit integers, $u = 2^w$, and write $u^\uparrow = 2^{\lceil w/2 \rceil}$ and $u^\downarrow = 2^{\lfloor w/2 \rfloor}$. A *recursive van Emde Boas tree* $V$ over $U$ stores a set $S \subseteq U$ as follows:
- the minimum $V.\min$, which is stored only here and not recursively, and the maximum $V.\max$;
- $u^\uparrow$ clusters $V.\mathrm{cluster}[c]$, which are van Emde Boas trees over $u^\downarrow$ elements. An element $x \ne V.\min$ with high $\lceil w/2 \rceil$ bits $c$ and low $\lfloor w/2 \rfloor$ bits $i$ is stored as $i$ in cluster $c$;
- a summary $V.\mathrm{summary}$, a van Emde Boas tree over $u^\uparrow$ elements that holds the indices of the nonempty clusters.

The operations are successor, predecessor, insertion and deletion. The *successor* of $x$ is the smallest element of $S$ greater than $x$, and the *predecessor* of $x$ is the largest element of $S$ smaller than $x$.

**Theorem.** Replacing the arrays of clusters by hash tables and omitting empty clusters reduces the space to $O(n \log w)$ for $n = |S|$, with all operations in $O(\log\log u)$ expected time.

**Proof.** Each nonempty cluster at each of the $O(\log w)$ levels of the recursion has one hash-table entry in its parent and one entry for its index in the summary at that level. Each stored element contributes to at most one nonempty cluster per level, so there are $O(n \log w)$ entries. Each lookup takes expected constant time.

## Depends on

- [Two-level van Emde Boas tree](van-emde-boas.md)
- [Time and space of recursive van Emde Boas trees](time-and-space-of-recursive-van-emde-boas-trees.md)

## Proof depends on

- [Time and space of recursive van Emde Boas trees](time-and-space-of-recursive-van-emde-boas-trees.md)

## Sources

- E. Demaine, *6.851: Advanced Data Structures*, Lecture 11 "Integer data structures" (scribe notes, Spring 2012, revised Fall 2017), MIT, <https://courses.csail.mit.edu/6.851/spring21/scribe/lec11.pdf>:
    - Section 6.
