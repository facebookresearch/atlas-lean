# Multiple-winner outcomes after non-transient cycles

Hold the input of a finite binary network fixed and write $F$ for
its excitation map on $\{0,1\}^m$. Allow zero inputs or $m=0$.
At state $x$, a multiple-winner step flips any nonempty subset of
the coordinates $i$ with $x_i\ne F_i(x)$, all evaluated at $x$.
If there are none, the only step is a loop at $x$. Reachability
allows zero or more steps.

A **non-transient cycle** here is a closed walk
$x^0,\ldots,x^r=x^0$ of $r\ge 1$ steps, with repetitions allowed,
satisfying the following condition. For each coordinate $i$ constant
along the walk, some $0\le j < r$ satisfies $x^j_i=F_i(x^j)$.
A changing coordinate has no further condition.

For a binary start $q$, its **outcomes** are all states reachable from
a vertex of a non-transient cycle reachable from $q$. This includes
states reached after leaving the cycle and includes stable states
reachable from $q$. In the empty network the empty tuple has itself
as its sole outcome.

## Expansion

Check the closed-walk convention, in particular a coordinate which
remains unstable but changes, a constant coordinate whose excitation
varies and a stable loop. Check exits as well as vertices on the cycle.

## Depends on

- [Binary gate networks and unstable variables](binary-gate-networks.md)
- [General multiple-winner transitions](general-multiple-winner-transitions.md)

## Proof depends on

None.

## Sources

This definition uses the conventions specified here. The reference is for background on the model.

- T. R. Shiple, [*Formal Analysis of Synchronous Circuits*](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1996/Archive/ERL-96-76.pdf), Berkeley dissertation (1996), UCB/ERL M96/76, §§2.3.1–2.3.2, Definitions 2.6, 2.9 and 2.11 and Theorems 2.12 and 2.15 (not read; unverified).
