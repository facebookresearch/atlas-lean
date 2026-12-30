# Difference equations whose solutions follow the run of a counter machine

Let $P$ be a [deterministic two-register Minsky program](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md) and $s_0$ a label. One can compute from $P$ and $s_0$ a number $n$ and finitely many difference polynomials $f_1,\dots,f_\ell,g$ with integer coefficients in the unknowns $X_1,\dots,X_n$ and their shifts $\sigma(X_1),\dots,\sigma(X_n)$ by one step, such that for $M=\mathbb N$ and for $M=\mathbb Z$ and for every field $L$ of characteristic zero the following are equivalent:

1. the run of $P$ from $\langle s_0,0,0\rangle$ is infinite, that is, it never reaches a label without instruction;
2. the system $f_1=\dots=f_\ell=0$, $g\ne0$ has a solution in $L^M$.

Here $g\ne0$ means that $g(\mathbf x)$ is not the zero sequence. If 1 holds, there is a solution whose entries are rational numbers.

## Depends on

- [Two-register Minsky programs and finite-run reachability](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)
- [Rings of sequences indexed by a monoid](right-shift-action.md)
- [Rings of M-polynomials](rings-of-m-polynomials.md)
- [Solutions of systems of M-polynomial equations](solutions-of-difference-equations.md)

## Proof depends on

None.

## Expansion

A good expansion writes out the system: one unknown sequence says whether the simulation has started, one for each label says which label is current, two contain the registers, and four test whether a register is $0$. The polynomial $g$ is not $0$ exactly at the start.

## Sources

- The statement and its proof are derived here.
