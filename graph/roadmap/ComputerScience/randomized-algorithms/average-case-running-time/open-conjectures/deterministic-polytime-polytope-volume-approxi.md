# Deterministic Polynomial-Time Polytope Volume Approximation

Can a deterministic algorithm, given a rational matrix $A$, a rational vector $b$ and an accuracy $\varepsilon>0$, approximate the volume of the bounded polytope $\{x:Ax\le b\}$ within a factor $1+\varepsilon$ in time polynomial in the bit size of $(A,b)$ and in $1/\varepsilon$?

**Question.** The input consists of integers $n,m\ge 1$, a matrix $A\in\mathbb{Q}^{m\times n}$ and a vector $b\in\mathbb{Q}^m$ written in binary, with total bit size $L$, such that

$$
P=\{x\in\mathbb{R}^n : Ax\le b\}
$$

is bounded and has nonempty interior, together with a rational $\varepsilon\in(0,1]$ whose reciprocal is given in unary. The dimension $n$ is part of the input. Is there a deterministic Turing machine that on every such input halts after $\mathrm{poly}(L,1/\varepsilon)$ steps and outputs a rational number $V$ with

$$
(1+\varepsilon)^{-1}\operatorname{vol}_n(P)\le V\le(1+\varepsilon)\operatorname{vol}_n(P),
$$

where $\operatorname{vol}_n$ is $n$-dimensional Lebesgue measure? A weaker form asks only for some fixed constant factor $c>1$ in place of $1+\varepsilon$, still in deterministic time polynomial in $L$. Randomness is not allowed: the same input must always produce an output meeting the bound.

## Depends on

- [The complexity class P](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Proof depends on

None.

## What would settle it

A deterministic algorithm with the stated running time and guarantee for all bounded full-dimensional $H$-polytopes settles the question positively; one achieving a fixed constant factor settles the weaker form. A negative answer requires showing that no deterministic polynomial-time algorithm achieves the guarantee on explicitly given polytopes, for instance by a hardness result under a standard complexity assumption that is consistent with the existence of the randomized algorithm of Dyer, Frieze and Kannan. The oracle lower bounds below do not suffice, since the input here is an explicit list of inequalities.

## Status

As of 2026-12-12, the cited sources pose this as an open question in the versions cited; this page does not certify its present status. Exact computation of the volume of an $H$-polytope is #P-hard (Dyer and Frieze). Dyer, Frieze and Kannan give a randomized fully polynomial approximation scheme for convex bodies given by membership oracles, which applies to $H$-polytopes. For bodies given only by a membership oracle, every deterministic polynomial-time algorithm has an approximation ratio exponentially large in $n$ (Elekes; Bárány and Füredi); these arguments rely on the oracle model and do not exclude deterministic algorithms for explicitly given polytopes, which is the gap the CPC article below takes as its starting point. Deterministic quasi-polynomial-time approximation is known for special families, such as restricted independent-set polytopes (Gamarnik and Smedira, preprint).

## Sources

- M. E. Dyer and A. M. Frieze, "On the complexity of computing the volume of a polyhedron", *SIAM Journal on Computing* 17(5) (1988).
- M. Dyer, A. Frieze and R. Kannan, "A random polynomial-time algorithm for approximating the volume of convex bodies", *Journal of the ACM* 38(1) (1991).
- G. Elekes, "A geometric inequality and the complexity of computing volume", *Discrete & Computational Geometry* 1 (1986).
- I. Bárány and Z. Füredi, "Computing the volume is difficult", *Discrete & Computational Geometry* 2 (1987).
- "Computing volume of a polytope and integrals in high dimensions deterministically", *Combinatorics, Probability and Computing*, [Cambridge Core](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/computing-volume-of-a-polytope-and-integrals-in-high-dimensions-deterministically/2D6C20EB7FDE79FB5EFA47CFE6B291E4): the introduction poses deterministic polynomial-time approximation of the volume of explicitly given polytopes and notes that the oracle lower bound does not cover it.
- D. Gamarnik and D. Smedira, "Computing the volume of a restricted independent set polytope deterministically", [arXiv:2312.03906v1](https://arxiv.org/abs/2312.03906v1) (preprint, cited for the special case only).
