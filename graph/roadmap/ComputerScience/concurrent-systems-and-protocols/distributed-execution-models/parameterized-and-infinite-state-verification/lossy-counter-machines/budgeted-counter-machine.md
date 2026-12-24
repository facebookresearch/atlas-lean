# The budgeted counter machine

Let $M$ be a Minsky machine with a finite set $C$ of counters taking values in $\mathbb N=\{0,1,\ldots\}$. Its budgeted machine $M^{\mathrm b}$ has the same counters and one fresh counter $B$. It keeps all original control locations and all zero-test rules. Replace each rule that increments $c\in C$ by a path that decrements $B$ and then increments $c$. Replace each rule that decrements $c\in C$ by a path that decrements $c$ and then increments $B$. Each replacement path joins the source and target of its original rule and has a fresh intermediate location used only by that path. Add one fresh designated terminal location $\ell_{\mathrm{bankrupt}}$ with no outgoing rules. At the source location of each original increment rule, add a zero-test rule on $B$ leading to this same location $\ell_{\mathrm{bankrupt}}$. There are no other added locations or rules.

## Depends on

- [Lossy counter machines](lossy-counter-machines.md)

## Proof depends on

None.

## Sources

- Philippe Schnoebelen, "Lossy Counter Machines Decidability Cheat Sheet", Reachability Problems (RP 2010), Lecture Notes in Computer Science, pp. 51–75, 2010, doi:10.1007/978-3-642-15349-5_4, Section 7.1 and Figure 2.
