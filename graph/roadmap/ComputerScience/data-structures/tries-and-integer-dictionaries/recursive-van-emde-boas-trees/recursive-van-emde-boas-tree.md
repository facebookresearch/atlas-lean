# Recursive van Emde Boas tree with excluded minimum

For $d \ge 0$ let $u_d = 2^{2^d}$. A *van Emde Boas tree* of depth $d$, with keys in $[u_d] = \{0, \dots, u_d - 1\}$, is one of the following. The *empty tree* represents no keys and has no extrema. At depth $0$, a *leaf* stores two cached extrema, a minimum and a maximum in $\{0, 1\}$, equal for a singleton, and represents the subset of $\{0, 1\}$ consisting of them. At depth $d + 1$, a *node* stores a cached minimum and a cached maximum, both in $[u_{d+1}]$, a *summary* tree of depth $d$, and $u_d$ *cluster* trees of depth $d$. In a valid node the minimum is *not* stored recursively: it is represented only by its cache. Every other key $x$ is written as $x = h\,u_d + \ell$ with $h = \lfloor x / u_d \rfloor$ and $\ell = x \bmod u_d$, both in $[u_d]$, and is represented by $\ell$ in the depth-$d$ cluster number $h$, and the summary represents exactly the set of indices of nonempty clusters. The raw constructors do not enforce these invariants.

## Remarks

The operations on these trees (membership, insertion, deletion and strict successor), their correctness and the bound of at most one immediate child invocation, into a cluster or the summary, for each of them are stated on the page [Recursive van Emde Boas trees with excluded minimum](recursive-tree-with-excluded-minimum.md); the closed form $u_d = 2^{2^d}$ of the universe size is on the page [Closed form for the universe size](universe-size-eq-pow.md).

## Sources

- E. D. Demaine, "Lecture 4: Divide and Conquer: van Emde Boas Trees", 6.046J Design and Analysis of Algorithms, MIT OpenCourseWare, 2015.
- T. H. Cormen, C. E. Leiserson, R. L. Rivest and C. Stein, "Introduction to Algorithms", 3rd edition, MIT Press, 2009.
- P. van Emde Boas, R. Kaas and E. Zijlstra, "Design and Implementation of an Efficient Priority Queue", Mathematical Systems Theory 10, 1977.
