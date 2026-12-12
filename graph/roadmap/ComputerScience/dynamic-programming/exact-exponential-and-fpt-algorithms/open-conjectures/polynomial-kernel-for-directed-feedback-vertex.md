# Polynomial kernel for directed feedback vertex set parameterized by solution size

Does Directed Feedback Vertex Set, parameterized by the solution size $k$, admit a polynomial kernel, that is, a polynomial-time reduction to an equivalent instance of size $k^{O(1)}$? The problem is fixed-parameter tractable, and the existence of a polynomial kernel has been a long-standing question.

An instance is a directed graph $G = (V, A)$ and an integer $k \ge 0$; it is a yes-instance if some $S \subseteq V$ with $|S| \le k$ makes $G - S$ acyclic. A kernelization for this parameterized problem is an algorithm that, given $(G, k)$, runs in time polynomial in $|V| + |A| + k$ and outputs an instance $(G', k')$ such that $(G', k')$ is a yes-instance exactly when $(G, k)$ is, and

$$
|V(G')| + |A(G')| + k' \le g(k)
$$

for a computable function $g$. The question asks whether there is a kernelization with $g(k) = k^{O(1)}$. A polynomial compression maps $(G, k)$ in polynomial time to an equivalent instance of size $k^{O(1)}$ of some fixed decision problem, not necessarily Directed Feedback Vertex Set; every polynomial kernel is a polynomial compression, and lower-bound techniques rule out compressions.

## What would settle it

A polynomial kernel would answer the question positively. A polynomial compression into a problem in NP would also do so: the problem is NP-complete, so composing the compression with a polynomial-time reduction from the target problem back to Directed Feedback Vertex Set gives a polynomial kernel. A compression into a problem outside NP does not by itself give a kernel. A proof that no polynomial compression exists unless $\mathrm{NP} \subseteq \mathrm{coNP}/\mathrm{poly}$ would answer it negatively in the standard conditional sense.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Chen, Liu, Lu, O'Sullivan and Razgon show the problem is [fixed-parameter tractable](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/fpt.md) with running time $O(4^k k!\, n^{O(1)})$, so it has a kernel of some computable size. The book of Fomin, Lokshtanov, Saurabh and Zehavi lists the polynomial kernel question among open problems. Preprints posted in December 2026, including one by Kundu, Lokshtanov, Panolan, Ramanujan, Saurabh and Zehavi, claim that no polynomial compression exists unless $\mathrm{NP} \subseteq \mathrm{coNP}/\mathrm{poly}$, even on restricted graph classes; these are unrefereed preprints.

## Depends on

- [Fixed-parameter tractable problems](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/fpt.md)

## Proof depends on

None.

## Sources

- J. Chen, Y. Liu, S. Lu, B. O'Sullivan, I. Razgon, "A fixed-parameter algorithm for the directed feedback vertex set problem", Journal of the ACM 55(5) (2008).
- F. V. Fomin, D. Lokshtanov, S. Saurabh, M. Zehavi, Kernelization: Theory of Parameterized Preprocessing, Cambridge University Press (2019).
- M. Kundu, D. Lokshtanov, F. Panolan, M. S. Ramanujan, S. Saurabh, M. Zehavi, "Directed Feedback Vertex Set has No Polynomial Kernel", arXiv:2612.15451v1 (unrefereed preprint).
