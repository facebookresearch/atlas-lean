# The counter-total bound detects loss in budgeted runs

Let $M$ be a Minsky machine with counter set $C$. Consider a finite lossy run of $M^{\mathrm b}$ from $(p,b,a)$ to $(q,b',a')$, where $p$ and $q$ are locations inherited from $M$, $b,b'\in\mathbb N$ are budget values, and $a,a'\in\mathbb N^C$ are the working-counter vectors. Record the transition rule used at each step. Then

$$
b'+\sum_{c\in C}a'_c\;\le\;b+\sum_{c\in C}a_c.
$$

Equality holds if and only if every recorded rule takes its actual source configuration to its actual target configuration under the reliable semantics, without any loss before or after the rule.

## Depends on

- [Lossy counter machines](lossy-counter-machines.md)
- [The budgeted counter machine](budgeted-counter-machine.md)

## Proof depends on

None.

## Sources

- Philippe Schnoebelen, "Lossy Counter Machines Decidability Cheat Sheet", Reachability Problems (RP 2010), Lecture Notes in Computer Science, pp. 51–75, 2010, doi:10.1007/978-3-642-15349-5_4, Section 2.2, equation (†), and Section 7.1, the counter bound and loss-detection properties following Figure 2.
