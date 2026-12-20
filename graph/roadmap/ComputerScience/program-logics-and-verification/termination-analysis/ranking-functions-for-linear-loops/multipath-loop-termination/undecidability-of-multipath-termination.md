# Undecidability of multipath termination in three variables

For each fixed $D\in\{\mathbb Z,\mathbb Q,\mathbb R\}$, no algorithm decides either of these problems on the indicated inputs:

1. Given a multipath linear-constraint loop on $D^n$, does it terminate from every state in $D^n$?
2. Given such a loop and a set $S\subseteq D^n$ specified by rational linear inequalities, does it terminate from every state in $S$?

Here the dimension $n$ is part of the loop description. Termination excludes every infinite execution from the indicated starts. The inputs use the finite matrix encoding in [Termination problems for multipath linear-constraint loops](multipath-termination-problems.md).

Both problems remain undecidable even with $n=3$ and a finite, input-dependent number of paths of the form

$$
B_i x\le b_i,\qquad x'=M_i x+d_i,
$$

with rational data and pairwise disjoint guards in $D^3$. At most one path can apply, and its update specifies at most one successor in the domain. The bound of three concerns variables, not paths. For the second problem it suffices to give $S=\{s\}$ for a specified $s\in\mathbb Z^3$.

## Remarks

The source's claims beyond the statement above. For a single affine path, in contrast, universal termination is decidable over all three domains, with rational constants over $\mathbb Q$ and $\mathbb R$ and integer constants over $\mathbb Z$ (Ben-Amram et al., §3.1, p. 21 and Theorem 3.5, p. 32).

## Depends on

- [Linear-constraint loops](../linear-constraint-loops.md)
- [Termination problems for multipath linear-constraint loops](multipath-termination-problems.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)
- [Universal termination of two-counter programs is undecidable](universal-termination-of-two-counter-programs.md)
- [Multipath loop associated to a counter program](counter-program-multipath-loop.md) (guarded version)

## Expansion

The survey uses one variable per counter and one for the label. It reports agreement of universal termination over the integers, rationals and reals for the generated loops, not for arbitrary loops. The simulation here uses the guarded version of the construction, not the displayed paths alone. An expansion should establish the following correspondences:

- For universal termination, reduce from mortality over **all** valid starting labels and counter values. Embed each infinite valid execution as a loop run in each domain. Conversely, recover a valid execution from an infinite run: check that the location is already an instruction label and that flooring just the counter coordinates preserves the guards and commutes with each unit update.
- For termination from a specified start, use the halting premise with both counters zero. Give each nonhalting control state a block entry and use the final label for halt. Translate a zero test by targeting the two successor entries. For a conditional decrement, target a separate decrement on the positive branch and the zero successor directly otherwise. Follow an increment or decrement by a test with both targets equal to its successor entry. Check the correspondence in both directions at block boundaries. The integer singleton consists of the entry label and zero counters. Flooring must fix that start; no rounding argument for a general initial polyhedron is required.

## Sources

- A. M. Ben-Amram, S. Genaim, J. Ouaknine and J. Worrell, *Termination Analysis of Linear-Constraint Programs*, [survey, arXiv:2509.06752v3](https://arxiv.org/pdf/2509.06752v3), §2.3, pp. 12–13 (termination and halting), §§2.3.2–2.3.3, pp. 16–17 (paths, initial sets and halting from one supplied configuration), §3.3, Theorem 3.7 and the reduction immediately following it, p. 38 (both problems, affine restriction, three domains and variable bound). The singleton case refers to that reduction from halting, not to a separate theorem. The contrast uses §3.1, pp. 21 and 32. The [v3 record](https://arxiv.org/abs/2509.06752v3) identifies the journal edition as [*Foundations and Trends in Programming Languages* 10(1–2), 2026, pp. 1–145](https://doi.org/10.1108/FTPGL-07-2025-0071) (not read; unverified).
- A. Tiwari, *Termination of Linear Programs*, CAV 2004, [author's copy](https://www.csl.sri.com/users/tiwari/papers/cav04.pdf), §6, program $P_7$ and the paragraph following it (PDF pp. 11–12). This is the earlier counter-machine argument for universal termination with strict guards and the integer/real observation. The non-strict formulation and the rational case above follow the survey.
