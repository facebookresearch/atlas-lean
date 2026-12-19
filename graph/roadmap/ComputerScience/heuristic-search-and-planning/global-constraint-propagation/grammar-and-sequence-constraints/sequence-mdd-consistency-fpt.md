# Fixed-parameter MDD consistency for SEQUENCE

MDD consistency of SEQUENCE is fixed-parameter tractable in the window length: an exact bounded-width status diagram supplies the second diagram for intersection-based support pruning.

Use [AMONG and SEQUENCE](sequence-constraint.md) and [MDD consistency](mdd-consistency.md). Let $X=(x_1,\ldots,x_n)$ have finite domains $D(x_i)$, let $1\le q\le n$ and $0\le l\le u\le q$, and let $S$ be a set of values. Let $M$ be an ordered MDD following the order of $X$. An **exact SEQUENCE diagram** is an ordered MDD $M'$ on the membership statuses $b_i=[x_i\in S]$, with $b_i$ ranging over $\{[a\in S]:a\in D(x_i)\}$, whose root-to-terminal paths are exactly the status words of the solutions of $\mathrm{SEQUENCE}(X,q,l,u,S)$, as for the [Boolean-status MDD](exact-sequence-mdd.md).

## Input encoding

Encode an instance as a bitstring containing one record for each of the $n+1$ layers of $M$, numbered vertices with distinguished root and terminal, the arcs and their value labels, the domain lists $D(x_i)$, and the integers $q,l,u$ in binary. Each distinct input value has a finite bitstring label and an explicit membership bit $[a\in S]$; the same label has the same membership bit wherever it occurs. Encode a nonnegative integer by its canonical binary expansion, preceded by its bit length in unary and a zero separator; encode a bitstring by its encoded length followed by its bits. Lists are length-prefixed, vertices are ordered by identifier within each layer, arcs by their source, label and target, and domain and membership lists by label. Only membership on these finitely many input values is relevant. Well-formedness is decidable in polynomial time, and malformed strings are rejected. Let $N$ be the length of this encoding.

The output is the supported-arc subdiagram, retaining the original labels and layer order, encoded in the same format. Use a leading zero bit for rejection and a leading one bit followed by the diagram encoding for a valid output. The bitstring running time charges for label comparisons, membership-table access and operations on the binary states; it does not assume a computable membership oracle for an arbitrary set $S$.

## Theorem

Given an exact SEQUENCE diagram $M'$ of width $O(2^{q-1})$, read through $[a\in S]$ as below, [intersection and support pruning](mdd-intersection-support-pruning.md) establishes MDD consistency of $\mathrm{SEQUENCE}(X,q,l,u,S)$ on $M$ in

$$
O\bigl(n+|V(M)|+|M|\,2^{q-1}\bigr)
$$

time and space. This bound does not count construction of the exact diagram and assumes constant-time membership tests for $S$ and outgoing-label lookup. It removes exactly the arcs of $M$ on no path satisfying SEQUENCE, not every complete path that fails SEQUENCE.

The [Boolean-status MDD](exact-sequence-mdd.md) is an exact SEQUENCE diagram of width at most $2^q=2\cdot 2^{q-1}$, with $O(n2^q)$ nodes and arcs, so it meets the hypothesis. With its construction included, some algorithm computes the encoded output from the encoded input in time at most $F(q)\,p(N)$, for a polynomial $p$, the computable function $F(q)=2^q$ and the input length $N$ defined above. In the form of [FPT time](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/fpttime.md), whose functions take the parameter $k$ as a separate argument, the encoded support-pruning problem is the function $R(x,k)$ that returns the encoded output when $x$ is a well-formed instance with window length $q=k$, and the encoding of a rejection otherwise; $R$ is computable in FPT time, with $f(k)=2^k$. This bitstring bound includes the costs of constructing the status diagram and of representing and processing its states, labels and arcs; the displayed unit-cost bound applies under its separate lookup assumptions.

For original, non-Boolean labels, the status diagram reads $[a\in S]$. Keep the original labels and distinct arcs of $M$: a lookup in the second diagram uses the membership status, rather than merging the arcs of $M$ that share a status. A root-to-terminal path of $M$ is represented in the intersection exactly when its status word is a root-to-terminal path of $M'$. The status choice follows the membership encoding of van Hoeve et al. (§2.2, p. 5).

## Remarks

The source's claims beyond the statement above. The proof of Bergman, Cire and van Hoeve's Corollary 1 (§4, p. 707) reads: "We know that there exists an exact MDD $M'$ of size $O(n2^{q-1})$ that represents $C$ (van Hoeve et al., 2006, 2009)."

## Depends on

- [AMONG and SEQUENCE constraints](sequence-constraint.md): the constraint and membership statuses.
- [MDD consistency](mdd-consistency.md): ordered diagrams, size and width.
- [An exact Boolean-status MDD for SEQUENCE](exact-sequence-mdd.md): bounded-width exact representation.
- [MDD intersection and support pruning](mdd-intersection-support-pruning.md): the algorithm whose result and cost the theorem states.
- [FPT time](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/fpttime.md): the computable fixed-parameter conclusion for the encoded problem.

## Proof depends on

- [An exact Boolean-status MDD for SEQUENCE](exact-sequence-mdd.md): existence and correctness of the exact diagram.
- [MDD intersection and support pruning](mdd-intersection-support-pruning.md): correctness and the width-dependent cost.

## Sources

- D. Bergman, A. A. Cire and W.-J. van Hoeve, *MDD propagation for sequence constraints*, Journal of Artificial Intelligence Research 50 (2014), 697–722, [doi:10.1613/jair.4199](https://doi.org/10.1613/jair.4199), §4, pp. 704–707, especially Theorem 2 and Corollary 1 with its proof. Read in the [publisher's PDF](https://www.jair.org/index.php/jair/article/download/10895/25983/20327).
- W.-J. van Hoeve, G. Pesant, L.-M. Rousseau and A. Sabharwal, *New filtering algorithms for combinations of among constraints*, Constraints 14(2) (2009), 273–292, [doi:10.1007/s10601-008-9067-7](https://doi.org/10.1007/s10601-008-9067-7). The authors' [copy](https://www.andrew.cmu.edu/user/vanhoeve/papers/new_filtering.pdf), §2.2, p. 5 (membership encoding), and §4, pp. 8–9 (exact automaton and unfolded-graph bound).
