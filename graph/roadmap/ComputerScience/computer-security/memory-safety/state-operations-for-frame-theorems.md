# State operations for the memory-safety frame theorems

For a state $s=(l,m)$, distinguish the identifiers of live blocks from those
that occur anywhere in the state. Write $I$ for the block identifiers and $X$
for the variable names. Then

$$
\begin{aligned}
\mathrm{blocks}(s)&=\{i\in I:\exists n\in\mathbb Z,\ (i,n)\in\mathrm{dom}(m)\},\\
\mathrm{ids}(s)&=\mathrm{blocks}(s)\\
 &\quad\cup\{i\in I:\exists n\in\mathbb Z,\ (i,n)\in\mathrm{ran}(l)\cup\mathrm{ran}(m)\}.
\end{aligned}
$$

Here $\mathrm{ran}$ denotes the set of values taken on the domain. A single
cell at any offset makes a block live. A pointer stored in a local variable or
heap cell contributes its identifier to $\mathrm{ids}(s)$ even if its block
has no cells.

Write $\mathrm{vars}(s)=\mathrm{dom}(l)\subseteq X$. For a command $c$,
$\mathrm{vars}(c)$ denotes its local variables. The convention here is to
count occurrences in both expressions and assignment targets. For sets $A,B$,
write $A\mathbin{\#}B$
when $A\cap B=\varnothing$.

For partial maps $f,g$ of the same type, $f\cup g$ has the union of their
domains as domain. It uses $f$ wherever $f$ is defined and $g$ on the rest.
Thus the left map takes precedence even on a key where the two disagree.
Use this operation separately on the two components:

$$
(l_1,m_1)\cup(l_2,m_2)=(l_1\cup l_2,m_1\cup m_2).
$$

For any bijection $\pi:I\to I$, the state $\pi\cdot s$ replaces each pointer
$(i,n)$ by $(\pi(i),n)$, both as a heap key and as a value in either map.
Variable names and all other values stay the same.

## Depends on

- [Values and states of the memory-safe language](values-and-states.md)
- [Expressions and commands of the memory-safe language](expressions-and-commands.md)

## Proof depends on

None.

## Sources

- A. Azevedo de Amorim, C. Hriţcu and B. C. Pierce, [*The Meaning of Memory Safety*](https://doi.org/10.1007/978-3-319-89722-6_4), POST 2018, §3.1, Fig. 2 and footnote 3, p. 84 (sets, union and renaming), pp. 85–86 (variable coverage, permutations and dangling pointers). See also [arXiv:1705.07354v3](https://arxiv.org/abs/1705.07354v3), §3.1, Fig. 2 and footnote 6, p. 6, and discussion before Theorem 4, p. 7.
