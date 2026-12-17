# An unchanged budgeted total detects loss-free execution

Let $M^{\mathrm b}$ be the budgeted machine of a Minsky counter machine $M$. Consider a finite lossy run of $M^{\mathrm b}$ whose initial and final locations are both locations of $M$. The sum of all counter values, including the budget counter, is equal at the two endpoints if and only if each step of the run can execute the same rule between the same configurations without any losses before or after that rule.

## Depends on

- [Lossy counter machines](lossy-counter-machines.md)
- [The budgeted counter machine](budgeted-counter-machine.md)

## Proof depends on

None.

## Sources

- Philippe Schnoebelen, "Lossy Counter Machines Decidability Cheat Sheet", Reachability Problems (RP 2010), Lecture Notes in Computer Science, pp. 51–75, 2010, doi:10.1007/978-3-642-15349-5_4, Section 7.1 (loss detection and Figure 2) and the proof of Proposition 7.1.
