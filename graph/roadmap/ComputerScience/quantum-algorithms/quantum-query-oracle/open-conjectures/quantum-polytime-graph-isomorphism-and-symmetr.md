# Quantum Polynomial-Time Graph Isomorphism (Symmetric-Group HSP)

Is graph isomorphism in BQP? More strongly, can a quantum computer solve the hidden subgroup problem over the symmetric group $S_n$ in time polynomial in $n$?

**Question.** (a) Graph isomorphism: given two graphs $G_1,G_2$ on the vertex set $\{1,\dots,n\}$ by their adjacency matrices, decide whether some permutation of $\{1,\dots,n\}$ maps the edges of $G_1$ exactly onto those of $G_2$ (see [directed graph isomorphism as a decision problem](../../../../TheoryOfComputation/randomized-and-quantum-complexity/graph-isomorphism-and-arthur-merlin-proofs/graph-iso-dec.md)). Is this problem in [BQP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/bqp.md)?

(b) Hidden subgroup problem over $S_n$: a function $f:S_n\to\{0,1\}^{\ell}$, with $\ell=\mathrm{poly}(n)$, is given as a quantum oracle $\lvert\pi\rangle\lvert y\rangle\mapsto\lvert\pi\rangle\lvert y\oplus f(\pi)\rangle$ (permutations encoded in $O(n\log n)$ bits), with the promise that for some subgroup $H\le S_n$ and all $\pi,\rho\in S_n$, $f(\pi)=f(\rho)$ exactly when $\pi H=\rho H$. Is there a quantum algorithm that, using time polynomial in $n$ (oracle calls counting as one step), outputs a generating set of $H$ with probability at least $2/3$, for every such $f$?

A positive answer to (b) gives one to (a): for connected $G_1,G_2$, the automorphism group of their disjoint union is the hidden subgroup of $\pi\mapsto\pi(G_1\sqcup G_2)$ on $S_{2n}$, and $G_1\cong G_2$ exactly when it contains a permutation exchanging the two vertex sets.

## Depends on

- [Directed graph isomorphism as a decision problem](../../../../TheoryOfComputation/randomized-and-quantum-complexity/graph-isomorphism-and-arthur-merlin-proofs/graph-iso-dec.md)
- [BQP](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/bqp.md)

## Proof depends on

None.

## What would settle it

A quantum polynomial-time algorithm for graph isomorphism settles (a); one for the hidden subgroup problem over $S_n$ settles (b). Evidence for a negative answer comes from lower bounds against classes of quantum algorithms; an unconditional proof that graph isomorphism is not in BQP would separate BQP from NP, since graph isomorphism lies in NP.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. The quantum query complexity of the hidden subgroup problem over any finite group is polynomial in the logarithm of the group order (Ettinger, Høyer and Knill), so the difficulty is in the processing time. Moore, Russell and Schulman show that strong Fourier sampling of single coset states fails for $S_n$, and Hallgren, Moore, Rötteler, Russell and Sen show that algorithms based on coset states need entangled measurements across $\Omega(n\log n)$ copies. Classically, Babai gives a quasi-polynomial-time algorithm for graph isomorphism, and graph isomorphism is in NP $\cap$ coAM (see [graph isomorphism is in NP and coAM](../../../../TheoryOfComputation/randomized-and-quantum-complexity/graph-isomorphism-and-arthur-merlin-proofs/graph-iso-in-np-coam.md)).

## Sources

- S. Hallgren, C. Moore, M. Rötteler, A. Russell and P. Sen, "Limitations of quantum coset states for graph isomorphism", *Journal of the ACM* (2010); STOC 2006, [arXiv:quant-ph/0511148](https://arxiv.org/abs/quant-ph/0511148).
- C. Moore, A. Russell and L. J. Schulman, "The symmetric group defies strong Fourier sampling", *SIAM Journal on Computing* (2008); FOCS 2005, [arXiv:quant-ph/0501056](https://arxiv.org/abs/quant-ph/0501056).
- M. Ettinger, P. Høyer and E. Knill, "The quantum query complexity of the hidden subgroup problem is polynomial", *Information Processing Letters* 91(1) (2004), [arXiv:quant-ph/0401083](https://arxiv.org/abs/quant-ph/0401083).
- L. Babai, "Graph isomorphism in quasipolynomial time", STOC 2016, [arXiv:1512.03547v2](https://arxiv.org/abs/1512.03547v2).
