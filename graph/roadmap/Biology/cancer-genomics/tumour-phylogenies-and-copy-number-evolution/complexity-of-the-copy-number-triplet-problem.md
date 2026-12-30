# Complexity of the copy-number triplet problem

Given two copy-number profiles, find a common ancestral profile minimizing the total directed event cost to both descendants. This is a building block of tumor copy-number phylogenetics.

In precise terms, let $d(u, v)$ be the [transformation distance](../branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/distance.md) of copy-number profiles $u, v \in \mathbb{N}^n$ for the
[cost function mdc](../branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/mdc.md): the least number of events that turn $u$ into $v$, where an event adds $1$ to, or subtracts $1$ from, all positive entries in an
interval of positions, and an entry $0$ stays $0$. The **copy-number triplet problem** asks, given $n$, two profiles $u, v \in \mathbb{N}^n$ and a number $k$, all
written in binary, whether there is a profile $c \in \mathbb{N}^n$ with

$$
d(c, u) + d(c, v) \le k .
$$

The statement considered here is: this problem belongs to the class [P](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md).

## Depends on

- [Transformation distance](../branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/distance.md)
- [The MEDICC cost function](../branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/mdc.md)
- [The complexity class P](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## What would settle it

Preserve the source's segment-event costs and zero-copy restrictions. Prove a polynomial-time exact algorithm in the binary encoding length, or an appropriate hardness reduction. A pseudo-polynomial algorithm already exists; merely being polynomial in the largest copy number is not a solution.

## Status

The cited sources pose this as an open question in the versions cited; this page does not certify its present status. The supporting open-problem statement is older or its status evidence is incomplete; check later literature before relying on it.

El-Kebir et al. give a pseudo-polynomial algorithm and an integer linear program for CN3 and state in their conclusions that its computational complexity remains open.

A partial result on another page:

- [Cheapest common ancestors of copy-number profiles with the same null positions](../branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/multi-copy-copy-number-profile-transformation/common-ancestors-of-profiles-without-null-positions.md): here the optimum has a closed form, so
  the open case is that some position is null in exactly one of the two profiles.

This page records the cited research question as a statement; it does not assert the statement, and it does not certify its present status.

## Sources

- M. El-Kebir et al., *Complexity and algorithms for copy-number evolution problems*, Algorithms for Molecular Biology 12 (2017), conclusions. <https://pmc.ncbi.nlm.nih.gov/articles/PMC5433102/>
