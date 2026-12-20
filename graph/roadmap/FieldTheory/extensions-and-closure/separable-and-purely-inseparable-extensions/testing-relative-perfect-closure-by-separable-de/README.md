# Testing relative perfect closure by separable degree

Let $E/F$ be a field extension and $x\in E$. Let $q$ be the exponential characteristic of $F$ ($1$ in characteristic zero and otherwise the prime characteristic). The relative perfect closure consists of those $y\in E$ with $y^{q^n}$ in the image of the structure map $F\to E$ for some natural number $n$. Then $x$ belongs to this intermediate field if and only if the natural separable degree of its minimal polynomial over $F$ is one. This polynomial degree counts its distinct roots in its splitting field; the minimal polynomial of a nonintegral element is taken to be zero, whose root set here is empty.

## Idea

Counting distinct roots disregards multiplicity: a minimal polynomial may have high degree even when it has only one distinct root. The test uses this distinction rather than searching for a powering exponent.

## Statements

- [Counting distinct minimal-polynomial roots tests relative perfect closure](counting-distinct-minimal-polynomial-roots-tests.md) — `mem_perfectClosure_iff_natSepDegree_eq_one`.
