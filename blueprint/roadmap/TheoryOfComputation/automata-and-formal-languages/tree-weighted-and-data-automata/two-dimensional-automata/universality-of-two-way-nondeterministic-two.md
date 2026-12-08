# Universality of two-way nondeterministic two-dimensional automata is undecidable

For nondeterministic automata reading a rectangular array of symbols with a head that may only move down or right, no algorithm decides whether every array is accepted, nor whether two such automata are equivalent; equivalence is decidable for the deterministic version.

A *two-dimensional word* is a finite rectangular array of symbols from a finite alphabet $\Sigma$, surrounded by a boundary symbol $\#$. A *two-dimensional automaton* $(Q,\Sigma,\delta,q_0,q_{\mathrm{accept}})$ has a finite set of states and a head starting in the upper-left corner; the transition function, a partial function defined on the states other than $q_{\mathrm{accept}}$, maps a state and the symbol under the head to a new state and a move up, down, left or right, and the automaton accepts by entering $q_{\mathrm{accept}}$; it is nondeterministic if $\delta$ maps to sets of such pairs. In a *two-way* two-dimensional automaton the head moves only down or right, so it reads each symbol at most once; in a *three-way* one it moves down, left or right.

**Theorem (Smith and Salomaa).** The universality problem for two-way nondeterministic two-dimensional automata is undecidable (Theorem 10 of arXiv:1904.11100v1).

Hence their equivalence problem is undecidable as well (Corollary 11 of arXiv:1904.11100v1).

By contrast, equivalence (and inclusion) of two-way deterministic two-dimensional automata over a general alphabet is decidable, emptiness of two-way nondeterministic two-dimensional automata is in P, and emptiness of unary three-way nondeterministic ones is NP-complete (Theorem 5 of the source: deciding whether some picture is accepted).

## Depends on

- [Decidability by multi-stack machines](../../../models-of-computation-and-computability/computability-theory/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [Emptiness of a linear bounded automaton on computable input slices is undecidable](../../../models-of-computation-and-computability/undecidable-language-and-automata-problems/emptiness-problem-for-linear-bounded-automata/exists-is-lba-not-computable-pred-forall.md)

## Expansion

The source reduces from emptiness of deterministic linear bounded automata; in terms of the linked result, fix its deterministic linear bounded automaton $F$ and map a code $c$ to a two-way nondeterministic two-dimensional automaton $\mathcal A_c$. It reads arrays whose rows are double encodings of configurations of $F$ and accepts exactly the arrays that are not halting computation tables of $F$ started on a fenced input of $e(c)$: it nondeterministically checks that some row is not a configuration, that the first row is not the initial configuration on a word of the slice of $e(c)$ (a regular set of a fixed shape, so this check depends on $e(c)$ and is computable from $c$), that the last row is not halting, or that some row does not follow from the previous one, a changed symbol being checked by a downward move in its column, and the double encoding letting a down-and-right head check leftward moves of $F$. So $\mathcal A_c$ accepts every array iff $F$ halts on no fenced input of $e(c)$, and the linked result gives the undecidability of universality.

## Sources

- Taylor J. Smith and Kai Salomaa, "Decision Problems for Restricted Variants of Two-Dimensional Automata", in *Implementation and Application of Automata (CIAA 2019)*, Lecture Notes in Computer Science 11601, 2019, pp. 222–234, doi:[10.1007/978-3-030-23679-3_18](https://doi.org/10.1007/978-3-030-23679-3_18); read in arXiv:1904.11100v1 ([arXiv](https://arxiv.org/abs/1904.11100v1)), whose numbering is used: Section 2 (Definitions 1–3), Section 4 (Theorem 8 on equivalence of deterministic two-way automata, Theorem 10 and Corollary 11) and Section 3 (emptiness).
