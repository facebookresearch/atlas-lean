# Solutions of the elliptic-curve discrete logarithm problem

Let $F$ be a finite field, let
$E$ be an elliptic curve over $F$ given by a Weierstrass equation, and let $P, Q \in E(F)$ with
$Q$ in the cyclic subgroup $\langle P \rangle$, so that $(E, P, Q)$ is an instance of the ECDLP.
Let $n$ be the order of $P$. Then there is an integer $0 \le k < n$ such that, for every integer
$m$, $Q = [m]P$ if and only if $m \equiv k \pmod n$. So the solutions of the instance form one
residue class modulo $n$, and $k$ is its unique representative in $\{0, \dots, n - 1\}$. For
$P = O$ this gives $n = 1$, $Q = O$ and $k = 0$.

Here $E(F)$ consists of the affine solutions over $F$ and the point at infinity $O$, under the
chord-and-tangent law written additively, and $[m]P$ is the $m$-fold sum of $P$, with $[0]P = O$
and $[-m]P = -[m]P$.

## Sources

- K. E. Lauter and K. E. Stange, SAC 2008 (arXiv:0803.0728v2), Problem 1 (ECDLP); S. D. Galbraith, *Mathematics of Public Key Cryptography*, Definition 13.0.1 and the introduction to Chapter 13.
