# Decidability of reachability for branching vector addition systems with states

Is the reachability problem decidable for $d$-dimensional branching vector addition systems with states (BVASS) in general dimension (in particular for dimensions $d \ge 3$)?

A $d$-dimensional *branching vector addition system with states* (BVASS) extends a $d$-dimensional VASS with finite control states $Q$ and counter vectors in $\mathbb{N}^d$ by adding binary branching transitions that merge two configurations $(q_1, v_1)$ and $(q_2, v_2)$ into a single configuration $(q, v_1 + v_2 + \delta)$ whenever $v_1 + v_2 + \delta \in \mathbb{N}^d$, alongside ordinary unary transitions and axiom (leaf) configurations. A derivation is therefore a finite tree of configurations rather than a linear run, and the *reachability problem* asks whether a given target configuration $(q, v) \in Q \times \mathbb{N}^d$ is derivable from the axiom configurations.

## Depends on

None.

## Proof depends on

None.

## Expansion

This node records an open decidability problem. A good expansion adds separate settled pages for: the formal definition of $d$-dimensional BVASS and derivation trees; decidability of coverability and boundedness for general BVASS and their exact complexities; the inter-reducibility between BVASS reachability and provability in multiplicative-exponential linear logic (de Groote, Guillaume, and Salvati); the non-elementary lower bounds (Lazić and Schmitz); decidability in dimension $1$; and decidability with computable semilinear reachability sets in dimension $2$ (Bizière, Hilaire, Leroux, and Sutre). This page stays a question until a settling source resolves it.

## What would settle it

Either a terminating decision procedure that decides BVASS reachability for arbitrary dimension $d \ge 1$, or a proof that BVASS reachability is undecidable for some finite dimension $d \ge 3$ (or for general unbounded dimension). Deciding coverability, boundedness, bounded-depth reachability, or fixed dimensions $d \le 2$ does not settle the general problem.

## Status

The cited 2025 source states that the decidability of BVASS reachability remains open in dimensions $d \ge 3$ and in arbitrary dimension; this page does not certify its present status. Coverability and boundedness are decidable in general dimension, reachability is decidable in dimension $1$, and Bizière, Hilaire, Leroux, and Sutre (MFCS 2025) proved that reachability for $2$-dimensional BVASS is decidable and that its reachability set admits a computable semilinear presentation. BVASS reachability is inter-reducible with provability in multiplicative-exponential linear logic (MELL).

## Sources

- C. Bizière, T. Hilaire, J. Leroux and G. Sutre, "On the Reachability Problem for Two-Dimensional Branching VASS", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, Schloss Dagstuhl, 2025, pp. 22:1–22:15, doi:10.4230/LIPIcs.MFCS.2025.22: Abstract and Section 1 (definition overview of BVASS, inter-reducibility with MELL, decidability in dimensions $1$ and $2$, and open status in higher dimensions).
- R. Lazić and S. Schmitz, "Nonelementary Complexities for Branching VASS, MELL, and Extensions", *ACM Transactions on Computational Logic* 16(3), 2015, article 20, arXiv:1401.6785v3: Section 1 and Section 1.2.3 (connection to MELL and complexity bounds).
