# Kinetic heap-ordered tree

A *kinetic heap-ordered tree* maintains the maximum of $n$ values that change continuously with time. It consists of a finite rooted tree $K$ with $n$ nodes and $n$ *elements* $f_1, \dots, f_n$, real functions of time placed one at each node. The elements are pairwise distinct linear functions $f_i(t) = a_i t + b_i$, and $a_i$ is the *slope* of $f_i$. More generally, the elements may form a family of *pseudo-lines*: continuous real functions such that any two of them, $f_i$ and $f_j$ with $i \ne j$, are equal at no more than one time $t_{ij}$, and at such a time the one that is smaller before $t_{ij}$ is larger after $t_{ij}$.

A placement of the elements is *heap-ordered* at time $t$ when, at every node, the value at time $t$ of its element is strictly greater than the values at time $t$ of the elements at its children. The structure starts at a time $t_0$ with a heap-ordered placement and runs for all $t \ge t_0$. An *event* is a time $t > t_0$ at which the element at a node $v$ and the element at a child of $v$ are equal and the child's element is the larger of the two just after $t$; the two elements are then exchanged, so that the placement stays heap-ordered just after $t$. Events at the same time are processed one at a time. The shape of the tree never changes, and no element is inserted, deleted or replaced. The *number of events processed* is the total number of such exchanges at times after $t_0$.

For an integer $k \ge 2$, a *kinetic $k$-heap* with $n$ elements is a kinetic heap-ordered tree whose tree is the complete $k$-ary tree on the nodes $0, 1, \dots, n-1$: the root is $0$, and the parent of a node $i \ge 1$ is $\lfloor (i-1)/k \rfloor$, the level-order layout of a $k$-ary heap. A *kinetic binary heap* is a kinetic $2$-heap.

For a finite rooted tree $K$, let $\Phi(K)$ be the number of pairs $(u, v)$ of nodes of $K$ such that $u$ is a proper ancestor of $v$. This is the number of edges of the transitive closure of $K$, with edges directed from the root towards the leaves. Counting each pair at its upper node gives the sum, over the nodes, of their numbers of proper descendants; counting it at its lower node gives the sum, over the nodes, of their depths, where the root has depth $0$.

## Depends on

- [Kinetic data structures: certificates, events and performance criteria](kinetic-data-structure-certificates-and-performance-criteria.md): events and flight plans in a kinetic data structure.
- [Parent index in a $d$-ary tree](../../heaps-and-priority-queues/d-ary-heap/dary-parent.md): the level-order parent index used for kinetic $k$-heaps.

## Proof depends on

None.

## Sources

- [G. D. da Fonseca and C. M. H. de Figueiredo, "Kinetic heap-ordered trees: tight analysis and improved algorithms", *Information Processing Letters* 85(3):165–169, 2003](https://doi.org/10.1016/S0020-0190%2802%2900366-6): Section 1 (heap-ordered trees, kinetic heap-ordered trees with linear elements, events as exchanges along an edge when the two values become equal, kinetic binary heaps and kinetic $k$-heaps), Section 2 (definition of $\Phi(K)$ and its top-down and bottom-up counts) and Section 4 (pseudo-lines; insertions, deletions and flight-plan changes are left aside). Locators as in the authors' preprint dated 22 June 2002, [readable copy](https://pageperso.lis-lab.fr/~guilherme.fonseca/kh.pdf).
