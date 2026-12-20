# Universal termination of two-piece linear integer loops is undecidable

**Theorem.** No multi-stack machine decides, given the code of a two-piece linear integer loop, whether every initial state in $\mathbb Z^n$ gives a finite execution. The input includes the dimension $n$ and the number $p$ of guard inequalities, not an initial state. Termination means that there is no infinite execution; no uniform bound on the number of steps is required.

See also: [Termination of two-piece linear integer loops from a polyhedral set is undecidable](polyhedral-start-termination-of-two-piece-linear-integer-loops.md).

## Depends on

- [Two-piece linear integer loops](two-piece-linear-integer-loops.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Expansion

- Link the undecidability of universal termination of two-counter programs (survey, Theorem 2.4). This prerequisite concerns all valid starting labels and counter values, not halting from one designated start.
- Supply the reduction to two linear updates. It must account for every integer starting vector, including those that do not encode valid counter configurations. The survey names the reduction but does not give its construction.

## Remarks

The source's claims beyond the statement above. The paragraph after Theorem 3.8 (§3.3, p. 38) reports a different restriction: in dimension two, with guard $x_1+x_2>0$ and a deterministic piecewise affine update on regions given by linear inequalities, termination is undecidable over the integers, rationals and reals. That statement does not limit the update to two pieces.

## Sources

- Amir M. Ben-Amram, Samir Genaim, Joël Ouaknine and James Worrell, *Termination Analysis of Linear-Constraint Programs*, [arXiv:2509.06752v3](https://arxiv.org/pdf/2509.06752v3) (2026), §2.3, pp. 12–13 (universal termination), §2.3.3, Theorem 2.4, p. 17 (counter programs), and §3.3, Theorem 3.8, p. 38 (case without an initial set). The [listing](https://arxiv.org/abs/2509.06752v3) records publication in *Foundations and Trends in Programming Languages* 10(1–2), 2026, pp. 1–145, [journal edition](https://doi.org/10.1108/FTPGL-07-2025-0071) (not read; unverified).
- On p. 38 the survey credits the two-piece result to Ben-Amram, Genaim and Masud (2012) (not read; unverified). For the two-variable result it credits Ben-Amram (2015) (not read; unverified) over the integers and Blondel and coauthors (2001) (not read; unverified) over the rationals and reals.
