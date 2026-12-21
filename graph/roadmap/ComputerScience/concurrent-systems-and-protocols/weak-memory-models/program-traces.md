# Program traces

Locations and values range over finite sets $\mathrm{Loc}$ and $\mathrm{Val}$, with a distinguished initial value $0 \in \mathrm{Val}$. A *trace* is the part of an [execution](rc11/rc11-consistent-executions.md) that comes before the choice of $\mathtt{rf}$ and $\mathtt{mo}$: events $0, \dots, k-1$ for some $k$, each labelled as a read, write or fence with a mode allowed for its kind; one *initial event* for each location $x$, labelled $\mathtt{W}^{na}(x, 0)$; a strict partial order $\mathtt{sb}$ in which each initial event precedes every event that is not an initial event; and a relation $\mathtt{rmw}$ whose pairs are immediate $\mathtt{sb}$-edges, in the two-sided sense of that page, from a read to a write of the same location with one of the five allowed pairs of modes.

A trace $t$ is a *prefix* of a trace $u$ if there is an injective map $f$ from the events of $t$ to those of $u$ that sends the initial event of $t$ for each location to that of $u$, keeps labels, satisfies $\mathtt{sb}_t(a, b) \Leftrightarrow \mathtt{sb}_u(f(a), f(b))$ and $\mathtt{rmw}_t(a, b) \Leftrightarrow \mathtt{rmw}_u(f(a), f(b))$, and whose image contains every $\mathtt{sb}_u$-predecessor of each of its events. A *renaming* of $t$ onto $u$ is a bijection between their events with the same four properties: initial events, labels, $\mathtt{sb}$ and $\mathtt{rmw}$.

The *program traces* of a program are two predicates on traces, *generated* and *full*, such that

1. every full trace is generated;
2. every prefix of a generated trace is generated;
3. if $t$ is full and there is a renaming of $t$ onto $u$, then $u$ is full.

## Sources

- O. Lahav, V. Vafeiadis, J. Kang, C.-K. Hur and D. Dreyer, "Repairing sequential consistency in C/C++11", *Proceedings of the 38th ACM SIGPLAN Conference on Programming Language Design and Implementation (PLDI 2017)*, 2017; the authors' copy of the paper, <https://plv.mpi-sws.org/scfix/paper.pdf> (its PDF dated 26 July 2018): Section 3.1 ("From programs to executions": the executions of a program, their closure under $\mathtt{sb}$-prefixes, and full executions).
