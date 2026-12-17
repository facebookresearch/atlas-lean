# Decidability of reachability for branching vector addition systems with states

Is the reachability problem decidable for $d$-dimensional branching vector addition systems with states (BVASS) in general dimension (in particular for dimensions $d \ge 3$)?

A $d$-dimensional *branching vector addition system with states* (BVASS) extends a $d$-dimensional VASS with finite control states $Q$ and counter vectors in $\mathbb{N}^d$ by adding binary branching transitions that merge two configurations $(q_1, v_1)$ and $(q_2, v_2)$ into a single configuration $(q, v_1 + v_2 + \delta)$ whenever $v_1 + v_2 + \delta \in \mathbb{N}^d$, alongside ordinary unary transitions and axiom (leaf) configurations. A derivation is therefore a finite tree of configurations rather than a linear run, and the *reachability problem* asks whether a given target configuration $(q, v) \in Q \times \mathbb{N}^d$ is derivable from the axiom configurations.

## Depends on

None.

## Proof depends on

None.

## Expansion

- **Definitions and conventions.** [Set-input reachability](branching-vass-reachability-set.md) gives the transition rules and least-closed-set semantics in the convention of Bizière, Hilaire, Leroux, and Sutre. [Binary deduction trees](binary-bvass-deduction-trees.md) give the zero-displacement split and zero-vector leaf convention of Lazić and Schmitz. The exact tree semantics for binary rules with displacements and arbitrary axiom configurations in the question, and the normalization relating it to these conventions, remain separate prerequisites.
- **Coverability and boundedness.** [Lossy reachability and leaf coverability](lossy-bvass-leaf-coverability.md) identifies the top-down leaf problem used in the lossy lower-bound proof; it does not address ordinary bottom-up coverability. Decidability of bottom-up coverability and boundedness in general dimension, together with their exact complexities, remains to be accounted for.
- **MELL correspondence.** Both reductions between ordinary BVASS reachability and provability in multiplicative-exponential linear logic, due to de Groote, Guillaume, and Salvati, remain separate results.
- **Non-elementary lower bounds.** The [Tower lower bound for lossy binary BVASS reachability](lossy-bvass-reachability-tower-hard.md) uses leaf coverability. The tower-checking construction and bounded-machine hardness premise in that proof are not represented by separate pages. The transfer to ordinary BVASS reachability and the lower bound for MELL provability remain separate steps.
- **Dimension one.** The decision procedure for ordinary BVASS reachability in dimension $1$ remains a separate result.
- **Dimension two.** The computable semilinear presentation of the reachability set and the resulting decision procedure remain to be accounted for. The proof uses the exploration definition, effective period-set operations, soundness and completeness, termination, and extraction of the semilinear presentation.

None of these settled results answers the arbitrary-dimension question.

## What would settle it

Either a terminating decision procedure that decides BVASS reachability for arbitrary dimension $d \ge 1$, or a proof that BVASS reachability is undecidable for some finite dimension $d \ge 3$ (or for general unbounded dimension). Deciding coverability, boundedness, bounded-depth reachability, or fixed dimensions $d \le 2$ does not settle the general problem.

## Status

The cited 2025 source states that the decidability of BVASS reachability remains open in dimensions $d \ge 3$ and in arbitrary dimension; this page does not certify its present status. Coverability and boundedness are decidable in general dimension, reachability is decidable in dimension $1$, and Bizière, Hilaire, Leroux, and Sutre (MFCS 2025) proved that reachability for $2$-dimensional BVASS is decidable and that its reachability set admits a computable semilinear presentation. BVASS reachability is inter-reducible with provability in multiplicative-exponential linear logic (MELL).

## Sources

- C. Bizière, T. Hilaire, J. Leroux and G. Sutre, "On the Reachability Problem for Two-Dimensional Branching VASS", *50th International Symposium on Mathematical Foundations of Computer Science (MFCS 2025)*, LIPIcs 345, Schloss Dagstuhl, 2025, pp. 22:1–22:15, doi:10.4230/LIPIcs.MFCS.2025.22: Abstract and Section 1 (definition overview of BVASS, inter-reducibility with MELL, decidability in dimensions $1$ and $2$, and open status in higher dimensions).
- R. Lazić and S. Schmitz, "Nonelementary Complexities for Branching VASS, MELL, and Extensions", *ACM Transactions on Computational Logic* 16(3), 2015, article 20, arXiv:1401.6785v3: Section 1 and Section 1.2.3 (connection to MELL and complexity bounds).
