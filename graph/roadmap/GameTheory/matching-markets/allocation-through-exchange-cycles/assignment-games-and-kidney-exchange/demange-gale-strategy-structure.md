# Strategy structure of two-sided markets with money

In two-sided buyer-seller markets with money and general continuous preferences, the core is a lattice and the buyer-optimal mechanism leaves no coalition of buyers a profitable misreport.

**Setting.** Finite sets $B$ of buyers and $S$ of sellers. Buyer $i$ matched with seller $j$ at payment $t$ gets utility $U_{ij}(t)$, and unmatched gets $U_{i0}$; seller $j$ gets $V_{ij}(t)$, and unmatched gets $V_{0j}$. Each $U_{ij}$ is continuous and strictly decreasing and each $V_{ij}$ continuous and strictly increasing, and for every pair there is a payment so high that the buyer prefers to stay unmatched and a payment so low that the seller does. An outcome is a matching with payments; it is stable (in the core) if individually rational and no buyer-seller pair can both gain by trading with each other at some payment.

**Theorem (Demange and Gale 1985).** (i) The set of stable payoff vectors is nonempty and forms a lattice under the coordinatewise order on buyers' utilities, with buyers' and sellers' interests opposed; in particular there are a buyer-optimal and a seller-optimal stable outcome. (ii) Under the mechanism choosing the buyer-optimal stable outcome, no coalition of buyers can misreport so that all its members are strictly better off; in particular truth-telling is a dominant strategy for each buyer.

With quasilinear utilities this specializes to the assignment game.

## Expansion

- Prove existence by a limit of discrete ascending-price procedures, using continuity and boundedness.
- Show that pointwise maxima of buyers' utilities over two stable outcomes are realized by a stable outcome, giving the lattice.
- Prove the coalitional non-manipulability with a blocking-pair argument comparing the reported and true buyer-optimal outcomes.

## Depends on

- [Assignment game](assignment-game-model.md)

## Proof depends on

None.

## Sources

- [Demange and Gale, The Strategy Structure of Two-Sided Matching Markets, Econometrica 53 (1985), 873](https://doi.org/10.2307/1912658)
