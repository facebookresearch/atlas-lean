# The budgeted counter machine

Let $M$ be a Minsky counter machine with finitely many control locations, counters taking values in $\mathbb N$, and rules for incrementing, decrementing, and testing for zero. Its budgeted machine $M^{\mathrm b}$ keeps the original locations and counters and adds a fresh counter $B$. Each increment rule on an original counter $c$ is replaced by two rules that first decrement $B$ and then increment $c$. Each decrement rule on $c$ is replaced by two rules that first decrement $c$ and then increment $B$. Each pair uses its own fresh intermediate location. Original zero tests are unchanged. For each original increment rule, add a rule from its source that tests $B$ for zero and goes to a fresh terminal location shared by these added zero-test rules. The terminal location has no outgoing rule.

## Depends on

- [Lossy counter machines](lossy-counter-machines.md)

## Proof depends on

None.

## Sources

- Philippe Schnoebelen, "Lossy Counter Machines Decidability Cheat Sheet", Reachability Problems (RP 2010), Lecture Notes in Computer Science, pp. 51–75, 2010, doi:10.1007/978-3-642-15349-5_4, Section 7.1, Figure 2.
