# The bankruptcy-restart counter machine

Let $M$ be a counter machine with designated original location $\ell_{\mathrm{init}}$. Take its budgeted machine $M^b$ and add a fresh restart location $\ell_1$ whose only outgoing instruction increments $B$ and enters $\ell_{\mathrm{init}}$. At $\ell_{\mathrm{bankrupt}}$, replace termination by a reset that processes the original counters in a fixed order. For each counter $c$, the reset repeatedly decrements $c$ and then increments $B$, transferring one unit at a time; a zero test on $c$ advances to the next counter or, for the last counter, returns to $\ell_1$. The reset uses fresh intermediate locations and has no other exits. If there are no original counters, bankruptcy has no incoming instruction and can be left terminal. The designated start is the all-zero configuration at $\ell_1$.

## Depends on

- [Lossy counter machines](lossy-counter-machines.md)
- [A counter machine on a budget](counter-machine-on-a-budget.md)

## Proof depends on

None.

## Sources

- Philippe Schnoebelen, "Lossy Counter Machines Decidability Cheat Sheet", Reachability Problems (RP 2010), LNCS, 2010, doi:10.1007/978-3-642-15349-5_4, Section 7.4 and Figure 4.
