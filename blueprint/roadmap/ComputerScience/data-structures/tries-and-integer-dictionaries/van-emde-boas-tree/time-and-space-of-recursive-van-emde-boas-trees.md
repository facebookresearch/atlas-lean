# Time and space of recursive van Emde Boas trees

This page is about the recursive van Emde Boas tree. The tree stores a set of $w$-bit integers by splitting each key into a high half and a low half. The page asks how fast the tree answers successor and predecessor queries and handles insertions and deletions in the word-RAM model, and how much space it uses.

Fix the universe $U = \{0, \dots, u - 1\}$ of $w$-bit integers, $u = 2^w$, and write $u^\uparrow = 2^{\lceil w/2 \rceil}$ and $u^\downarrow = 2^{\lfloor w/2 \rfloor}$. For $x \in U$, the *successor* of $x$ in a set $S \subseteq U$ is the smallest element of $S$ greater than $x$, and its *predecessor* is the largest element of $S$ smaller than $x$. In the *word-RAM model*, memory consists of $w$-bit words, and arithmetic and bitwise operations on a word take constant time. A *recursive van Emde Boas tree* $V$ over $U$ stores a set $S \subseteq U$ as follows:
- the minimum $V.\min$, which is stored only here and not recursively, and the maximum $V.\max$;
- $u^\uparrow$ clusters $V.\mathrm{cluster}[c]$, which are van Emde Boas trees over $u^\downarrow$ elements. An element $x \ne V.\min$ with high $\lceil w/2 \rceil$ bits $c$ and low $\lfloor w/2 \rfloor$ bits $i$ is stored as $i$ in cluster $c$;
- a summary $V.\mathrm{summary}$, a van Emde Boas tree over $u^\uparrow$ elements that holds the indices of the nonempty clusters.

**Theorem.** A recursive van Emde Boas tree supports successor, predecessor, insertion and deletion in $O(\log\log u) = O(\log w)$ time in the word-RAM model, using $\Theta(u)$ space.

**Proof.** Let $T(u)$ be the time of one operation on a tree over $u$ elements. Each operation makes at most one recursive call on a structure over at most $u^\uparrow \le \sqrt{2u}$ elements, plus $O(1)$ work. A successor query recurses into its own cluster if its low half is below that cluster's maximum, and otherwise it recurses into the summary. An insertion into an empty cluster only sets that cluster's minimum, so recursing into the summary as well costs only $O(1)$ extra. So $T(u) \le T(\sqrt{2u}) + O(1)$, which gives $T(u) = O(\log\log u)$.

## Depends on

- [Two-level van Emde Boas tree](van-emde-boas.md)

## Proof depends on

- [Two-level van Emde Boas tree](van-emde-boas.md)

## Sources

- E. Demaine, *6.851: Advanced Data Structures*, Lecture 11 "Integer data structures" (scribe notes, Spring 2012, revised Fall 2017), MIT, <https://courses.csail.mit.edu/6.851/spring21/scribe/lec11.pdf>:
    - Section 4, Theorem 1.
