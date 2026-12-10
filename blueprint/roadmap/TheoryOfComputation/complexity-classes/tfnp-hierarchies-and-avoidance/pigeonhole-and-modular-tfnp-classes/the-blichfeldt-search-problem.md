# The BLICHFELDT search problem

This page defines BLICHFELDT, the computational analogue of Blichfeldt's theorem. Its input is a lattice basis together with a finite set of integer points that a small circuit describes succinctly.

For a full-rank basis $B\in\mathbb Z^{n\times n}$ let $\mathcal L=B\mathbb Z^n$ be the lattice it generates. The lattice determinant is $\det\mathcal L=|\det B|$. For a positive integer $s$, write $[s]=\{0,\dots,s-1\}$.

A **value function** representation of a finite $S\subseteq\mathbb Z^n$ is a pair $(s,V_S)$ with $V_S$ a circuit mapping indices $z\in[s]$ to elements of $S$. In the source, $V_S$ has $\lceil\log s\rceil$ binary inputs that encode $z$, and $(s,V_S)$ represents $S$ when $z\mapsto V_S(z)$ is a bijection from $[s]$ onto $S$.

Throughout, $z,w$ denote indices in $[s]$ and $x,y$ denote vectors in $\mathbb Z^n$.

**Definition.** The search problem **BLICHFELDT** is as follows. Input: $B$ and $(s,V_S)$. Output: if $s<\det\mathcal L$, the zero vector; otherwise one of: an index $z$ with $V_S(z)\notin S$ or $z\ne w$ with $V_S(z)=V_S(w)$; a vector $x\in S\cap\mathcal L$; or $x\ne y\in S$ with $x-y\in\mathcal L$.

## Depends on

- [Search problems](../../total-search-problems/is-search-problem.md)

## Proof depends on

None.

## Sources

- Katerina Sotiraki, Manolis Zampetakis and Giorgos Zirdelis, "PPP-Completeness with Connections to Cryptography", FOCS (2018), arXiv:1808.06407. The source defines the problem BLICHFELDT in its section on BLICHFELDT.
