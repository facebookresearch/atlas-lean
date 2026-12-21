# Reliable loops correspond to lossy loops on a budget

Let $M$ be a Minsky counter machine, let $M^{\mathrm b}$ be its budgeted machine, and fix a configuration $(\ell,\mathbf a)$ of $M$, where $\ell$ is the control location and $\mathbf a$ lists the original counter values. A nonempty finite sequence of steps without losses returns from $(\ell,\mathbf a)$ to itself in $M$ if and only if there is some $b\in\mathbb N$ such that a nonempty finite sequence of lossy steps returns from $(\ell,b,\mathbf a)$ to itself in $M^{\mathrm b}$, with $b$ the value of the budget counter.

## Depends on

- [Lossy counter machines](lossy-counter-machines.md)
- [The budgeted counter machine](budgeted-counter-machine.md)

## Proof depends on

- [An unchanged budgeted total detects loss-free execution](budgeted-run-loss-detection.md)

## Sources

- Philippe Schnoebelen, "Lossy Counter Machines Decidability Cheat Sheet", Reachability Problems (RP 2010), Lecture Notes in Computer Science, pp. 51–75, 2010, doi:10.1007/978-3-642-15349-5_4, Section 7.2, Proposition 7.1.
