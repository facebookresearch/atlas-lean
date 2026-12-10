# Y-fast tries in linear space

This page is about y-fast tries, a structure for a set of $w$-bit integers. A y-fast trie places an x-fast trie on a few representatives and keeps small balanced search trees below it. The page asks how fast the structure answers predecessor and successor queries, how fast it handles updates, and how much space it uses.

Work in the *word-RAM model* with word size $w$: memory consists of $w$-bit words, and arithmetic and bitwise operations on a word take constant time; all time and space bounds below are in this model, and a hash-table lookup takes expected constant time. Fix the universe $U = \{0, \dots, u - 1\}$ of $w$-bit integers, $u = 2^w$, and a stored set $S \subseteq U$ with $n = |S|$. The *successor* of $x$ is the smallest element of $S$ greater than $x$, and the *predecessor* of $x$ is the largest element of $S$ smaller than $x$. An *x-fast trie* is a hash table of all prefixes of the stored keys, searched by binary search over prefix lengths. A *y-fast trie* on $S$ combines an x-fast trie on $\Theta(n/w)$ representatives with balanced search trees of size $\Theta(w)$ below, which hold the elements of $S$.

**Theorem.** *Y-fast tries* answer predecessor and successor queries in $O(\log\log u)$ time and support insertions and deletions in $O(\log\log u)$ amortized expected time, using $\Theta(n)$ space.

**Proof.** The binary search over the $w$ prefix lengths takes $O(\log w)$ hash lookups. Indirection charges the $O(w)$-time top-level updates to the $\Theta(w)$ updates in a bottom tree.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. Demaine, *6.851: Advanced Data Structures*, Lecture 11 "Integer data structures" (scribe notes, Spring 2012, revised Fall 2017), MIT, <https://courses.csail.mit.edu/6.851/spring21/scribe/lec11.pdf>:
    - Section 6.
