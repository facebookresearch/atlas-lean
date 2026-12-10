# Events of a kinetic heap-ordered tree: exactly the size of its transitive closure

In a kinetic heap-ordered tree whose elements move linearly, or more generally as pseudo-lines, the worst-case number of swap events is exactly the number of ancestor–descendant pairs of the tree; for a binary heap on $n$ elements this is $\Theta(n \log n)$.

Let $K$ be a rooted tree whose nodes hold elements $f_1, \dots, f_n$, each a linear function of time (more generally, a family of pseudo-lines: any two meet at most once and cross there). The tree is *heap-ordered* when every node's element exceeds those of its children. As time increases, an *event* occurs when a node's element becomes equal to a child's; the two elements are exchanged, which restores heap order. There are no insertions, deletions or flight-plan changes, and simultaneous events are processed one at a time. Let

$$\Phi(K) = \sum_{v} \#\{\text{proper descendants of } v\} = \sum_{v} \operatorname{depth}(v),$$

the number of edges of the transitive closure of $K$ (edges directed from the root to the leaves; the root has depth $0$).

**Theorem.** The maximum, over all choices of linear elements and starting time, of the number of events processed by $K$ is exactly $\Phi(K)$.

- *Upper bound.* At time $t$ let $\Phi'(K_t)$ be the number of pairs $(f, g)$ with $g$ a descendant of $f$ whose slope exceeds that of $f$, so that $g$ will overtake $f$ later. Then $0 \le \Phi'(K_t) \le \Phi(K)$, and each event decreases $\Phi'$ by at least $1$.
- *Lower bound.* If all elements are tangent to the parabola $y = t^2$ and the start time is small enough, every element eventually reaches the root, rising one level per event, so at least $\sum_v \operatorname{depth}(v) = \Phi(K)$ events occur.

**Corollary.** A kinetic binary heap on $n$ elements processes $\Theta(n \log n)$ events in the worst case. A kinetic $k$-ary heap processes $\Theta(n \log n / \log k)$ events; taking $k = \Theta(\log n)$ and scheduling only the first child to overtake each parent gives total processing time $\Theta(n \log^2 n / \log \log n)$.

Counting bottom-up gives a per-element bound: an element $f$ moves up one level at most as many times as $f$ has ancestors of smaller slope.

The source notes that its analysis remains valid when the elements form a family of pseudo-lines. It leaves two further cases open, as of its publication in 2003: the number of events under insertions, deletions and changes of flight plan, where for $n$ insertions and $n$ deletions starting from an empty heap it cites an $O(n \sqrt{n} \log n)$ upper bound and an $\Omega(n \log n)$ lower bound; and the number of events when the elements are non-linear functions of time, for which it reports no result. Its pseudo-line remark already covers those non-linear families in which any two elements meet at most once and cross there.

## Depends on

- [Kinetic data structures: certificates, events and performance criteria](kinetic-data-structure-certificates-and-performance-criteria.md)

## Proof depends on

- [Kinetic data structures: certificates, events and performance criteria](kinetic-data-structure-certificates-and-performance-criteria.md)

## Expansion

- Lemma: lines tangent to y = t^2 started early enough force every element to the root, giving at least Phi(K) events.
- Lemma: the slope-ordered descendant-pair potential Phi' is at most Phi(K) and drops by at least one at every event (case analysis on the swapped parent p, child c1 and the other children of p).
- Computation: a complete binary tree on n nodes has sum of depths Theta(n log n); a complete k-ary tree has Theta(n log n / log k).

## Sources

- [G. D. da Fonseca and C. M. H. de Figueiredo, "Kinetic heap-ordered trees: tight analysis and improved algorithms", *Information Processing Letters* 85(3):165–169, 2003](https://doi.org/10.1016/S0020-0190%2802%2900366-6): Section 2: definition of $\Phi(K)$, Lemma 1 (lower bound with lines tangent to $y = t^2$), Lemma 2 (potential $\Phi'$ decreases at each event), Theorem 3, Corollary 4 and Theorem 5 (per-element bound); Section 3 ($k$-ary heaps and $k = \Theta(\log n)$); Section 4 (the analysis remains valid for pseudo-lines; the questions left open on insertions, deletions, flight-plan changes and non-linear functions of time)
- [G. D. da Fonseca and C. M. H. de Figueiredo, "Kinetic heap-ordered trees: tight analysis and improved algorithms", *Information Processing Letters* 85(3):165–169, 2003, authors' preprint — readable copy](https://pageperso.lis-lab.fr/~guilherme.fonseca/kh.pdf)
