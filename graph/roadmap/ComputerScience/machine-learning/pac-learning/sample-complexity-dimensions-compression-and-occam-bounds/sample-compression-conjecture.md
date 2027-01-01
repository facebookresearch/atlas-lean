# Sample compression conjecture

Does every binary concept class of VC dimension d admit a sample-compression scheme of size O(d)? This asks whether learnability always has a compact explanation in terms of retained examples.

## What would settle it

Quantify over concept classes and realizable finite labeled samples. Construct compression/reconstruction maps with total size O(d), including the paper's accounting for side information, such that reconstruction agrees with every sample label. Unlimited auxiliary information would trivialize the claim.

## Status

The cited sources pose this as an open question in the versions cited; this page does not certify its present status.

Cai, Gupta, Jiang and Liaw (preprint) state that the sample compression conjecture is a longstanding open problem and give schemes of size O(d^2 log^2 d), resolving the weaker polynomial-size question; the linear-size conjecture of Floyd and Warmuth is not resolved there.

This page records the cited research question and asserts no theorem or present-status certification.

## Expansion

Link a definition of the scheme with side information used in the question (Cai et al., §1, p. 2, before Figure 2).
For a set $X$ and a class $C \subseteq \{0,1\}^X$, the two maps and the nonnegative integer bounds $k,b$
are fixed for the class. They must work for every finite sample $S$ whose labels all agree with some $c \in C$.
The compressor sends an unordered subset of at most $k$ labelled pairs from $S$ and a string of at most $b$ bits.
From just these two inputs the reconstructor must return a function $X \to \{0,1\}$ that agrees with every
label in $S$ but need not belong to $C$. The linked ordered-list scheme instead counts list entries and
allows repetitions.

## Depends on

- [Realizable labellings on a finite set: the trace family](sample-complexity-and-combinatorial-dimensions/finite-traces-of-a-concept-class/trace-family.md)
- [Shattering a finite set by realizing every trace](sample-complexity-and-combinatorial-dimensions/finite-traces-of-a-concept-class/trace-family-eq-univ-iff.md)
- [Finite VC dimension of a binary class: bounded sizes of shattered sets](sample-complexity-and-combinatorial-dimensions/finite-traces-of-a-concept-class/vc-dim-trace-family-le.md)
- [Labelled sample compression scheme](sample-compression-schemes/labelled-sample-compression-scheme.md) (compression and reconstruction maps only)

## Proof depends on

None.

## Sources

- Yang Cai et al., *Near-Quadratic Sample Compression for All VC Classes*, arXiv:2611.25011v1 (2026), abstract and §1. <https://arxiv.org/abs/2611.25011v1>
