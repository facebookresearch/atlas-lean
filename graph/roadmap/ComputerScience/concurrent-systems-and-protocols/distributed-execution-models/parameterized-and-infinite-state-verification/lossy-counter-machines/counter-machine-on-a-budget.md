# A counter machine on a budget

Let $M$ be a counter machine with finitely many control locations and finitely many counters taking nonnegative integer values. Its instructions increment one counter by one, decrement a positive counter by one, or test a counter for zero without changing it. The budgeted machine $M^b$ adds a fresh counter $B$ and a fresh terminal location $\ell_{\mathrm{bankrupt}}$. Replace each increment of an original counter $c$ by a decrement of $B$ followed by an increment of $c$. At the source of that increment, add the alternative of testing $B$ for zero and going to $\ell_{\mathrm{bankrupt}}$. Replace each decrement of $c$ by a decrement of $c$ followed by an increment of $B$. Each two-instruction replacement uses its own fresh intermediate location, with only the indicated second instruction leaving it. Keep every original zero test unchanged.

## Depends on

- [Lossy counter machines](lossy-counter-machines.md)

## Proof depends on

None.

## Sources

- Philippe Schnoebelen, "Lossy Counter Machines Decidability Cheat Sheet", Reachability Problems (RP 2010), LNCS, 2010, doi:10.1007/978-3-642-15349-5_4, Section 7.1 and Figure 2.
