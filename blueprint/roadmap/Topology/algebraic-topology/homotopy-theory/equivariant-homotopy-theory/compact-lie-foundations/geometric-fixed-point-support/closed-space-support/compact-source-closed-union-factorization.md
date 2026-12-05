# Compact maps factor through a closed union stage

Let $X=\operatorname{colim}_mX_m$ be the union of a sequence of closed inclusions of CGWH spaces, with the union topology. Every continuous map from a compact Hausdorff space $K$ to $X$ factors continuously through some $X_m$. A homotopy with compact Hausdorff domain factors through one common stage as well.

## Proof sketch

Suppose a compact subset $C\subseteq X$ is not contained in a stage. Choose distinct $x_m\in C\setminus X_m$, after passing to an increasing subsequence if necessary. Every subset of the chosen points has finite intersection with each stage, hence is closed in the union since the stages are T1. The chosen points therefore form an infinite closed discrete subspace of the compact space $C$, a contradiction. The image of $K$ is consequently contained in a stage. A closed stage has its original subspace topology in the union, so the factor is continuous. Apply the same argument to $K\times I$ for a homotopy. Equivariant maps retain equivariance when the stages are invariant.

## Depends on

- [Compactly generated weak Hausdorff spaces](../../../../based-spaces-and-maps/homotopy-products-and-retracts/compactly-generated-weak-hausdorff-space.md)

## Sources

- J. Peter May, A Concise Course in Algebraic Topology, University of Chicago Press, 1999 — [checked source](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), Chapter 5 §§1–2 pp. 39–41, closed diagonal, closed pushouts, closed sequential unions and exponential correspondence.
- M. A. Mandell, J. P. May, S. Schwede and B. Shipley, Model categories of diagram spectra, Proceedings of the London Mathematical Society (3) 82 (2001), 441–512 — [checked source](https://www.math.uni-bonn.de/~schwede/MMSS.pdf), Definition5.6 and following compact-space paragraph p458.
