# Reliable runs of a budgeted machine match original runs

Let $M$ be a Minsky machine with counter set $C$, let $p,q$ be original control locations, and let $a,a'\in\mathbb N^C$. There is a finite reliable run of $M$ from $(p,a)$ to $(q,a')$ if and only if there exist $b,b'\in\mathbb N$ and a finite reliable run of $M^{\mathrm b}$ from $(p,b,a)$ to $(q,b',a')$, where the middle coordinate is the value of $B$. A run of length zero is allowed on either side.

## Depends on

- [Lossy counter machines](lossy-counter-machines.md)
- [The budgeted counter machine](budgeted-counter-machine.md)

## Proof depends on

None.

## Sources

- Philippe Schnoebelen, "Lossy Counter Machines Decidability Cheat Sheet", Reachability Problems (RP 2010), Lecture Notes in Computer Science, pp. 51–75, 2010, doi:10.1007/978-3-642-15349-5_4, Section 7.1, the two simulation properties following Figure 2.
