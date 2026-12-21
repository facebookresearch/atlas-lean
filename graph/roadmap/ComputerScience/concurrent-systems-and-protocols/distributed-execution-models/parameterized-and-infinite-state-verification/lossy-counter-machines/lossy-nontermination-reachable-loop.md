# An infinite lossy run exists exactly when a loop is reachable

Let $s$ be a configuration of a lossy counter machine. There is an infinite sequence of lossy steps starting at $s$ if and only if a finite sequence of lossy steps, possibly of length zero, leads from $s$ to a configuration $t$ from which a nonempty finite sequence of lossy steps returns to $t$.

## Depends on

- [Lossy counter machines](lossy-counter-machines.md)

## Proof depends on

None.

## Sources

- Philippe Schnoebelen, "Lossy Counter Machines Decidability Cheat Sheet", Reachability Problems (RP 2010), Lecture Notes in Computer Science, pp. 51–75, 2010, doi:10.1007/978-3-642-15349-5_4, Lemma 4.1 and Facts 2.1 and 2.3.
