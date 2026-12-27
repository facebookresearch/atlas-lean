# Andersen's analysis can report an unrealizable pointer

Even for normalized assignments without allocation, Andersen's analysis need not return the precise flow-insensitive points-to sets.

Specifically, take six distinct variables $p,q,r,x,y,g$ and the assignment set

$$A = \{p := {*}r,\quad r := \&q,\quad r := {*}x,\quad x := \&g,\quad y := x,\quad {*}x := r,\quad {*}x := y\}.$$

Let $\mathrm{pt}_A$ denote the least solution of Andersen's inclusion constraints for this set. Then

$$q \in \mathrm{pt}_A(p) \quad\text{but}\quad q \notin \mathrm{pt}_{\mathrm{exact}}(p).$$

That is, no sequence of these assignments starting with all cells undefined and reading only initialized cells makes $p$ point to $q$.

## Depends on

- [Andersen's inclusion constraints](andersen-s-inclusion-constraints.md)
- [Precise flow-insensitive points-to sets for normalized assignments](precise-points-to-sets.md)

## Proof depends on

None.

## Background

- [Steensgaard's unification constraints](steensgaard-s-unification-constraints.md)
- [Andersen's analysis is at least as precise as Steensgaard's](andersen-s-analysis-is-at-least-as-precise-as-ste.md)

## Sources

- S. Blackshear, B.-Y. E. Chang, S. Sankaranarayanan and M. Sridharan, [*The Flow-Insensitive Precision of Andersen's Analysis in Practice*](https://plv.colorado.edu/bec/papers/sas11-ptaprecision.pdf), SAS 2011, authors' conference copy, §2, Definition 1 and Example 1, PDF p. 4 (precision, the assignments and the spurious edge, with $g$ for $g_1$), and §3.1, Figure 1 and the refutation tree following Example 5, PDF pp. 7–8 (incompatible pointer values).
- A. Møller and M. I. Schwartzbach, [*Static Program Analysis*](https://cs.au.dk/~amoeller/spa/spa.pdf), Aarhus University lecture notes, 15 October 2026, §§11.1–11.2, pp. 154–156 (initialization, inclusion constraints and the precision gap). Exercise 11.4, p. 157, treats a separate loss of precision when normalizing an assignment with multiple dereferences.
- The notes credit that normalization example to S. Horwitz, *Precise Flow-Insensitive May-Alias Analysis is NP-Hard*, ACM Transactions on Programming Languages and Systems 19(1), 1997, pp. 1–6 (not read; unverified).
