# Priority prefixes at one school

Consider finitely many students and just one school $c$, with nonnegative integer capacity $q$ and a strict total priority order. The school ranks every student above an empty seat. Each student strictly ranks $c$ and the outside option of remaining unassigned. List those who prefer $c$ to the outside option as $s_1,\ldots,s_m$ in decreasing priority at $c$, and set $r=\min(q,m)$.

Among capacity-feasible assignments, the individually rational ones with no justified envy are exactly the assignments with roster

$$
\{s_1,\ldots,s_j\},\qquad 0\le j\le r,
$$

and all other students unassigned. The prefix of length zero is empty. Here individual rationality requires each assigned student to prefer $c$ to being unassigned. Justified envy means an unassigned student who wants $c$ outranks a student on the roster.

Of these $r+1$ assignments, exactly the one with $j=r$ is stable. The other $r$ are wasteful: a student who wants the school remains unassigned while a seat is vacant. This includes $q=0$ or $m=0$, when only the empty roster occurs and there are no wasteful prefixes.

## Depends on

- [The school-choice model and stability](school-choice-model.md)
- [Blocking pairs: waste and justified envy](blocking-pairs.md)

## Expansion

Check the priority convention against the school-choice model and separate the cases where capacity or the number of willing students limits the roster.

## Sources

The classification is derived here from the definitions in [the school-choice model](school-choice-model.md) and [the blocking-pair condition](blocking-pairs.md).
