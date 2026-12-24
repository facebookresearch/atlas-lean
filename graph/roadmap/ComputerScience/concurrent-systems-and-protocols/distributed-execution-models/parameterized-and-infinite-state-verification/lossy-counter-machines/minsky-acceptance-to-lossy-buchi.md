# Reliable Minsky acceptance reduces to lossy Büchi acceptance

Let $M$ be a Minsky machine with distinct counters $c_1,\ldots,c_n$, where $n\ge 1$, and with designated initial and accepting locations $\ell_{\mathrm{init}}$ and $\ell_{\mathrm{end}}$. Form $M'$ from $M^{\mathrm b}$ by adding two distinct fresh locations $\ell_0$ and $\ell_1$. At $\ell_0$ add a self-loop incrementing $B$ and an edge to $\ell_1$. From $\ell_1$ add an edge to $\ell_{\mathrm{init}}$. Both edges that change location test $c_1$ for zero, since the working counters are zero at those points on runs from the specified start. No edge enters $\ell_0$ from another location.

Add a reset route from $\ell_{\mathrm{end}}$ to $\ell_1$. It processes $c_i$ in order for $1\le i\le n$: a transfer decrements $c_i$ and then increments $B$, and a zero test on $c_i$ advances to the next counter, or returns to $\ell_1$ when $i=n$. The reset starts with the first test or decrement at $\ell_{\mathrm{end}}$; all other reset locations, including the location for repeated transfers from $c_1$, are fresh and have no exits to the simulation. The reset adds the transferred units to the existing budget rather than replacing it. These are the only added rules.

Then $M$ has a finite reliable run, possibly empty, from $\ell_{\mathrm{init}}$ with every counter zero to $\ell_{\mathrm{end}}$ with any counter values if and only if $M'$ has an infinite lossy run from $\ell_0$ with every counter, including $B$, zero that visits $\ell_1$ infinitely often.

## Depends on

- [Lossy counter machines](lossy-counter-machines.md)
- [The budgeted counter machine](budgeted-counter-machine.md)

## Proof depends on

- [Reliable runs of a budgeted machine match original runs](budgeted-reliable-run-equivalence.md)
- [The counter-total bound detects loss in budgeted runs](budgeted-run-loss-bound.md)

## Sources

- Philippe Schnoebelen, "Lossy Counter Machines Decidability Cheat Sheet", Reachability Problems (RP 2010), Lecture Notes in Computer Science, pp. 51–75, 2010, doi:10.1007/978-3-642-15349-5_4, Section 7.3, Proposition 7.3 and Figure 3.
