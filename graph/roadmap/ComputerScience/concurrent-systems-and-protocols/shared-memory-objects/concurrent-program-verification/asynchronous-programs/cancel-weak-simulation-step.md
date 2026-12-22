# Dispatch correspondence for the weak simulation with cancel

Let $P(C')$ be the [weak simulator with cancel](cancel-weak-simulation-program.md) of a [clocked resetting machine](clocked-reset-machine.md) $C'$ with location set $L'$. At any configuration with location in $L'$ and no pending instance of $\mathrm{main}$, let $i$ count pending instances of $I$, let $v_j$ count pending instances of $H_j$ for $j\in\{1,2,3\}$, and let $N=i+v_1+v_2+v_3$.

The dispatches that end in $L'$ fall into exactly two cases. A faithful dispatch follows a legal step of $C'$ from the current location and counter values $(v_1,v_2,v_3)$, giving the corresponding next location and counter counts and preserving $N$. Such a step is available exactly when it is legal and, for an increment or the zero branch of a test, $i>0$. The other case is a false zero guess: at a test of counter $j$ with $i>0$ and $v_j>0$, dispatching $I$ takes the zero branch, sets the count of $H_j$ to zero, leaves every other count unchanged, and reduces $N$ by $v_j$.

## Depends on

- [Clocked resetting machine](clocked-reset-machine.md)
- [Weak counter-machine simulation by a program with cancel](cancel-weak-simulation-program.md)
- [Asynchronous programs with cancel](asynchronous-programs-with-cancel.md)

## Proof depends on

None.

## Sources

- Pierre Ganty and Rupak Majumdar, "Algorithmic verification of asynchronous programs", ACM Transactions on Programming Languages and Systems 34(1), Article 6, 2012, doi:10.1145/2160910.2160915; arXiv:1011.0551v3, Section 7.5, Figure 7 and the faithful-simulation and buffer-loss arguments in the proof of Theorem 7.11, pp. A:36–A:37.
