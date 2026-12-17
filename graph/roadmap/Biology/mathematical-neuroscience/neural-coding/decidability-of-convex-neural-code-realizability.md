# Decidability of convex open-set realizability for combinatorial neural codes

It is open whether there exists an algorithm that decides, for every finite combinatorial neural code, whether the code is convex, that is, realized by convex open sets in some Euclidean space; Chen, Frick and Shiu pose this question.

**Codes.** A combinatorial code on $n\ge 1$ neurons is a set $\mathcal{C}\subseteq 2^{[n]}$ of subsets of $[n]=\{1,\dots,n\}$ (codewords). It is convex if there are $d\ge 1$ and convex open sets $U_1,\dots,U_n\subseteq\mathbb{R}^d$ with

$$\mathcal{C}\cup\{\emptyset\}=\bigl\{\{i\in[n]:x\in U_i\}:\ x\in\mathbb{R}^d\bigr\}\cup\{\emptyset\}.$$

The empty codeword does not affect convexity. Codes are given as finite lists of subsets of $[n]$.

**Question.** Is there an algorithm that, on input $n$ and a code $\mathcal{C}\subseteq 2^{[n]}$, halts and correctly reports whether $\mathcal{C}$ is convex?

## What would settle it

A decision procedure with a proof of correctness and termination, or a proof that the convexity problem is undecidable (for example by a reduction from an undecidable problem).

## Status

Status (as of 2026-12-12): Open problem as posed by Chen, Frick and Shiu (2019, Question 4.5). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

Chen, Frick and Shiu write that "the convexity decision problem is unresolved, so we pose it here", stating Question 4.5: "Is the problem of determining whether a code is convex, decidable?" They prove that deciding whether a code is locally good (equivalently, a good-cover code) is undecidable, and that deciding whether a code is locally great, a superset of the convex codes, is decidable; their discussion repeats that the problem "remains open for determining whether $\mathcal{C}$ is convex". Kunin, Lienkaemper and Rosen proved that deciding convexity is NP-hard. Curto et al. studied which codes are convex, Lienkaemper, Shiu and Woodstock found obstructions to convexity, and Cruz, Giusti, Itskov and Kronholm compared open and closed convex codes.

## Depends on

None.

## Proof depends on

None.

## Expansion

A formal statement defines combinatorial codes as finite sets of finite subsets of $[n]$, convex open realizations in $\mathbb{R}^d$ for some $d$, and the decision problem as a set of codes encoded as natural numbers. The open problem is the proposition `Computable (fun C : Code => decide (IsConvex C))`, or its negation.

## Sources

- A. Chen, F. Frick and A. Shiu, *Neural codes, decidability, and a new local obstruction to convexity*, SIAM Journal on Applied Algebra and Geometry 3 (2019), 44–66; Question 4.5 and Section 6 in arXiv:1803.11516v2. <https://doi.org/10.1137/18m1186563>
- A. Kunin, C. Lienkaemper and Z. Rosen, *Oriented matroids and combinatorial neural codes*, Combinatorial Theory 3 (2023). <https://doi.org/10.5070/c63160427>
- C. Curto et al., *What makes a neural code convex?*, SIAM Journal on Applied Algebra and Geometry 1 (2017), 222–238. <https://doi.org/10.1137/16M1073170>
- C. Lienkaemper, A. Shiu and Z. Woodstock, *Obstructions to convexity in neural codes*, Advances in Applied Mathematics 85 (2017), 31–59. <https://doi.org/10.1016/j.aam.2016.11.006>
- J. Cruz, C. Giusti, V. Itskov and B. Kronholm, *On open and closed convex codes*, Discrete & Computational Geometry 61 (2019), 247–270. <https://doi.org/10.1007/s00454-018-00050-1>
