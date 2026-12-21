# Termination of two-piece linear integer loops from a polyhedral set is undecidable

The input consists of a two-piece linear integer loop of dimension $n$ and a rational polyhedron given by $C\in\mathbb Q^{m\times n}$ and $d\in\mathbb Q^m$, with $m\ge 0$. The allowed starting states are its integer points

$$
S_0=\{x\in\mathbb Z^n:Cx\le d\},
$$

where the inequalities are componentwise. Only the initial state is restricted by $S_0$. At each step the loop checks its own guard $Bx\ge b$ and chooses the update according to whether $x_i\le 0$ or $x_i>0$.

**Theorem.** No multi-stack machine decides whether every execution starting in $S_0$ is finite. The answer is yes when $S_0$ is empty. With no rows in $C$, every integer vector is allowed as a start. The dimension, loop data and initial inequalities all form part of the input.

**Encoding convention.** Extend the integer list for the loop by $m$, then the entries of $C$ in row order and of $d$ in coordinate order. Write each rational as its reduced numerator followed by its positive denominator, including $0/1$ for zero. Apply the loop page's binary convention to the whole list, with just one initial prefix bit. This representation is a convention here.

## Depends on

- [Two-piece linear integer loops](two-piece-linear-integer-loops.md)
- [Rational polyhedron](../is-rational-polyhedron.md)
- [Integer points](../integer-points.md)
- [Decidability by multi-stack machines](../../../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Two-counter machines are universal](../../../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-counter-machines-are-universal.md)

## Expansion

- Use the halting conclusion of the linked theorem: the deterministic two-counter machine starts at its designated initial state with both counters zero. Supply the reduction, including the choice of initial inequalities and the equivalence between halting and termination from the specified set. The survey identifies the reduction from two-counter programs but does not spell it out.

## Sources

- Amir M. Ben-Amram, Samir Genaim, Joël Ouaknine and James Worrell, *Termination Analysis of Linear-Constraint Programs*, [arXiv:2509.06752v3](https://arxiv.org/pdf/2509.06752v3) (2026), §§2.2.1–2.2.2, p. 9 (polyhedra and integer points), §2.3, pp. 12–14 (termination and empty conjunction), §2.3.2.1, p. 16 (polyhedral initial set), §2.3.3, p. 17 (counter halting) and §3.3, Theorem 3.8, p. 38 (case with an initial set and the reduction credit). The survey attributes the result to Ben-Amram, Genaim and Masud (2012) (not read; unverified).
