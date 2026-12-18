# π-calculus processes for Minsky instructions

Let a two-counter Minsky program have instructions numbered $1$ through $n$, with $n\ge 1$. Use pairwise distinct channels $q_1,\ldots,q_n$ for instruction positions and $u_i,d_i,z_i$ for the increment, decrement, and reset commands of counter $i\in\{1,2\}$. Write $a.P$ for $a(b).P$ and $\bar a.P$ for $\nu b.(\overline a\langle b\rangle.P)$, with $b$ distinct from $a$ and not free in $P$. An omitted continuation is $0$, and bound dummy names are chosen fresh at each use.

At position $m\in\{1,\ldots,n\}$, an instruction that increments counter $i$ and jumps to $j$ is represented by $!(q_m.\bar u_i.\bar q_j)$. An instruction that decrements a positive counter $i$ and jumps to $j_+$, or leaves a zero counter unchanged and jumps to $j_0$, is represented by

$$
!\bigl(q_m.\nu x.\nu y.(\overline{d_i}\langle x\rangle.\bar q_{j_+}+\overline{z_i}\langle y\rangle.\bar q_{j_0})\bigr).
$$

All jump destinations lie in $\{1,\ldots,n\}$. The dummy names $x,y$ are distinct and fresh for the channels and continuations. Their restrictions enclose the entire choice, so both summands have output prefixes as guards. The choice itself does not test the counter value.

## Depends on

- [Plain π-terms](../hierarchical-pi-calculus-terms/term.md)
- [Prefixes](../hierarchical-pi-calculus-terms/prefix.md)
- [Guarded choices](../hierarchical-pi-calculus-terms/choice.md)
- [Two-register Minsky programs and finite-run reachability](../../../TheoryOfComputation/equivalence-of-models/counter-machines/two-register-minsky-programs-and-reachability.md)

## Proof depends on

None.

## Sources

- Emanuele D’Osualdo and C.-H. Luke Ong, "On Hierarchical Communication Topologies in the π-calculus", ESOP (2016), doi:10.1007/978-3-662-49498-1_7; arXiv:1601.01725v2, Section 2.1, p. 8 (nullary actions), and Appendix F.2, p. 41 (instruction translation).
