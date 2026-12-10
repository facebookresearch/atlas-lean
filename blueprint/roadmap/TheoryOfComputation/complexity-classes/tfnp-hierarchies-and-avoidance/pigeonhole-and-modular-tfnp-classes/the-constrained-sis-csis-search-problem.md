# The constrained SIS (cSIS) search problem

This page defines cSIS, the constrained Short Integer Solution problem. It is a variant of the Short Integer Solution problem over $\mathbb Z_q$ in which solutions are binary vectors subject to two families of modular linear constraints.

Let $\ell$ be a positive integer, let $q\le2^\ell$ be a positive integer, and let $\mathbb Z_q$ denote the integers modulo $q$. Let $n,d,m$ be positive integers.

- $A\in\mathbb Z_q^{n\times m}$ is an arbitrary matrix.
- $G\in\mathbb Z_q^{d\times m}$ is binary invertible in the sense of [Binary invertible matrix](binary-invertible-matrix.md), so $m=d\ell+k$ for some $k\ge0$.
- $b\in\mathbb Z_q^d$ is a target vector.

For vectors, $\equiv$ is entrywise congruence modulo $q$, and $Ax\equiv0$ means that $Ax$ is the zero vector modulo $q$.

**Definition.** The search problem **cSIS (constrained SIS)** is as follows. Input: $A\in\mathbb Z_q^{n\times m}$, a binary invertible $G\in\mathbb Z_q^{d\times m}$ and $b\in\mathbb Z_q^d$ with $m\ge(n+d)\ell$. Output: $x\in\{0,1\}^m$ with $Ax\equiv0$ and $Gx\equiv b\pmod q$, or $x\ne y\in\{0,1\}^m$ with $A(x-y)\equiv0$ and $Gx\equiv Gy\equiv b\pmod q$. No circuit appears in the input.

## Depends on

- [Search problems](../../total-search-problems/is-search-problem.md)
- [Binary invertible matrix](binary-invertible-matrix.md)

## Proof depends on

None.

## Sources

- Katerina Sotiraki, Manolis Zampetakis and Giorgos Zirdelis, "PPP-Completeness with Connections to Cryptography", FOCS (2018), arXiv:1808.06407. The source defines the problem cSIS in its section on cSIS.
