# Two-register Minsky programs and finite-run reachability

A configuration is a triple $\langle s,m,n\rangle\in\mathbb N^3$. As in a [counter-machine state](counter-state.md), $s$ is the current instruction label and $m,n$ are the register contents; here there are exactly two registers. The [counter operations](counter-instr.md) are combined with explicit control transfers. A deterministic program $P$ is a finite set of instructions, with at most one instruction for each source label $s$:

- $s\to\langle t,1,0\rangle$ and $s\to\langle t,0,1\rangle$ increment the first and second register, respectively, and move to $t$.
- $s\to\langle t,-1,0\rangle(\langle t',0,0\rangle)$ and $s\to\langle t,0,-1\rangle(\langle t',0,0\rangle)$ test the first and second register, respectively. If the tested register is positive, decrement it and move to $t$; if it is zero, leave both registers unchanged and move to $t'$. The other register is unchanged in either case.

The notation $P:\mathfrak a\to\mathfrak b$ means a finite sequence of these steps, possibly empty, takes $\mathfrak a$ to $\mathfrak b$. These atomic steps are not the separate [indexed-list steps](counter-step.md) of the [bounded-execution model](counter-exec-n.md).

## Depends on

- [Counter-machine states](counter-state.md)
- [Counter-machine instructions](counter-instr.md)

## Proof depends on

None.

## Sources

- F. Wolter and M. Zakharyaschev, “Undecidability of the unification and admissibility problems for modal and description logics,” *ACM Transactions on Computational Logic* 9(4), article 25, 2008, [doi:10.1145/1380572.1380574](https://doi.org/10.1145/1380572.1380574); read as the [authors' accepted manuscript, March 2007, 19 pp.](https://titan.dcs.bbk.ac.uk/~michael/uni0.pdf). Locators refer to that manuscript: §2, pp. 4–5, the instruction forms, the determinism assumption and the finite-run relation.
- M. Zakharyaschev, F. Wolter and A. Chagrov, “Advanced Modal Logic,” in D. M. Gabbay and F. Guenthner (eds.), *Handbook of Philosophical Logic*, 2nd ed., vol. 3, Kluwer, 2001, pp. 83–266; read as the [authors' copy](https://titan.dcs.bbk.ac.uk/~michael/WolterCh.ps), §4.1, p. 145 of that copy (instruction forms and finite-run reachability).
