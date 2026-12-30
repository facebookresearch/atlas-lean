# Power decay of the signed square-difference functional

There are absolute constants $a_0\gt 0$ and $C_0\lt \infty$ such that, for every positive integer $N$ and every square-difference-free set $A\subseteq[N]$,

$$
Y(N,A)\le C_0N^{-a_0}.
$$

Here $Y(N,A)$ is the functional of [The signed square-difference functional](signed-square-difference-functional.md).

This bound is claimed in OpenAI (2026), an unrefereed preprint; this step follows its argument.

## Depends on

- [The signed square-difference functional](signed-square-difference-functional.md)

## Proof depends on

- [The weighted recurrence over exceptional prime sets](exceptional-prime-recurrence.md)
- [Positive proportion of good cycle residues](good-square-residue-assignments.md)
- The uniform bound on the finite initial range.

## Sources

- OpenAI, [“A power saving for square-difference-free sets”](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/A-power-saving-for-square-difference-free-sets-September-24-2026/paper.pdf#page=46), September 24, 2026, Theorem 9.2 and its strong induction (pp. 46–47).
- [Formal development's form of the decay bound, with one prime family fixed at every length](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/SquareDifference/UniformInduction.lean#L28-L84).
- The only source given for this statement is OpenAI's published material (the openai/math repository at revision 3344da59), which we have not read; we have not checked the statement against a source.
