# Maximum on a compact set

Let \(X\) be a topological space and \(L\) a linearly ordered type with a topology in which every upper ray \([a,\infty)\) is closed. If \(D\subseteq X\) is nonempty and compact and \(f:X\to L\) is continuous on \(D\), there is \(x\in D\) satisfying \(f(y)\leq f(x)\) for every \(y\in D\).

## Idea

A nonempty compact image in a linear order with closed upper rays has a greatest element. For real-valued functionals this gives the compact-to-attainment direction of the James criterion.

## Statements

- [A continuous function attains its maximum on a nonempty compact set](compact-functional-attainment.md)

## Sources

- W. B. Moors, A Gentle Introduction to James’ Weak Compactness Theorem and Beyond, Methods of Functional Analysis and Topology 25 (2019), 35–83. [Source edition](https://mfat.imath.kiev.ua/article/2019/01/mfat_2019_01_1142.pdf). Compact-to-attainment implication in James compactness; scalar extreme-value theorem
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [IsCompact.exists_isMaxOn](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/Compact.lean#L273).
