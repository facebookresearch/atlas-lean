# Reachability from a fixed configuration of a fixed Minsky program is undecidable

There exist a deterministic two-register Minsky program $P$ and a configuration $\mathfrak a\in\mathbb N^3$ such that no algorithm decides, given $\mathfrak b\in\mathbb N^3$, whether $P:\mathfrak a\to\mathfrak b$. Both the program and the initial configuration are fixed; the input is the full target configuration, not just its instruction label.

### Machine and reachability conventions

A [counter-machine state](counter-state.md) records a program counter and register contents; here the state is written $\langle s,m,n\rangle$, for the current label $s$ and the two register values $m,n$. In the source, the [counter operations](counter-instr.md) are combined with explicit control transfers. The program is a finite set, with at most one instruction per source label $s$. For each of the two registers the source uses the following instruction forms:

- $s\to\langle t,1,0\rangle$ or $s\to\langle t,0,1\rangle$: increment the indicated register and move to $t$.
- $s\to\langle t,-1,0\rangle(\langle t',0,0\rangle)$ or $s\to\langle t,0,-1\rangle(\langle t',0,0\rangle)$: if the indicated register is positive, decrement it and move to $t$; otherwise leave both registers unchanged and move to $t'$. The other register is unchanged in each case.

These are the atomic steps in this result, rather than the separate steps of the [indexed-list model](counter-step.md). As in [bounded execution](counter-exec-n.md), reachability tests a finite run: $P:\mathfrak a\to\mathfrak b$ means that some finite sequence of the source's instruction steps, possibly empty, starts at $\mathfrak a$ and ends at $\mathfrak b$.

## Depends on

- [Counter-machine states](counter-state.md)
- [Counter-machine instructions](counter-instr.md)
- [One step of a counter machine](counter-step.md)
- [Bounded execution of a counter machine](counter-exec-n.md)
- [Decidability by multi-stack machines](../../computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

Wolter and Zakharyaschev recall this fixed-program fact, citing Chagrov and Chagrov–Zakharyaschev. A good expansion records the prerequisites of a proof with the same fixed program, fixed starting configuration and variable target triple. The [universality of two-counter machines](two-counter-machines-are-universal.md) is related, but the variable-program halting problem is not the fixed-program reachability statement.

## Sources

- F. Wolter and M. Zakharyaschev, “Undecidability of the unification and admissibility problems for modal and description logics,” *ACM Transactions on Computational Logic* 9(4), article 25, 2008, [doi:10.1145/1380572.1380574](https://doi.org/10.1145/1380572.1380574); read as the [authors' accepted manuscript, March 2007, 19 pp.](https://titan.dcs.bbk.ac.uk/~michael/uni0.pdf). Locators refer to that manuscript: §2, pp. 4–5, the instruction forms, determinism, finite-run relation and the fixed-program fact on p. 5.
- M. Zakharyaschev, F. Wolter and A. Chagrov, “Advanced Modal Logic,” in D. M. Gabbay and F. Guenthner (eds.), *Handbook of Philosophical Logic*, 2nd ed., vol. 3, Kluwer, 2001, pp. 83–266; read as the [authors' copy](https://titan.dcs.bbk.ac.uk/~michael/WolterCh.ps), §4.1, p. 145 (instruction and reachability conventions) and §4.4, p. 155 (fixed program and fixed starting configuration, credited to Chagrov 1990b).
