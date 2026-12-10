# Vertical reservations and the over-and-above choice rule

A finite set `$\mathcal I$` of individuals compete for `$q$` identical positions; each individual needs one position and has a distinct merit score `$\sigma(i) \ge 0$`. There is a finite set `$\mathcal R$` of _reserve-eligible categories_ and a general category `$g \notin \mathcal R$`, and each individual belongs to exactly one of them: `$\rho(i) = c \in \mathcal R$` if `$i$` is a member of `$c$`, and `$\rho(i) = \varnothing$` if `$i$` is in the general category. For `$I \subseteq \mathcal I$` write `$I^c = \{i \in I : \rho(i) = c\}$` and `$I^g = \{i \in I : \rho(i) = \varnothing\}$`.

For each `$c \in \mathcal R$`, `$q^c$` positions are set aside for the members of `$c$`, and the other `$q^o = q - \sum_{c \in \mathcal R} q^c$` positions are _open_. Capacities are natural numbers, and we assume `$\sum_{c \in \mathcal R} q^c \le q$`. The set of _vertical categories_ of positions is `$\mathcal V = \mathcal R \cup \{o\}$`. A member of `$c \in \mathcal R$` is eligible for category-`$c$` positions, and every individual is eligible for open positions; `$\mathcal I^v$` is the set of individuals eligible for category-`$v$` positions. In Lean, membership and vertical position categories both use `Option κ`: `none` means general-category membership in `ρ`, but open positions in the vertical index.

- A _single-category choice rule_ for `$v \in \mathcal V$` is a function `$C^v : 2^{\mathcal I} \to 2^{\mathcal I^v}$` with `$C^v(I) \subseteq I \cap \mathcal I^v$` and `$|C^v(I)| \le q^v$` for every `$I \subseteq \mathcal I$`.
- A _choice rule_ is a tuple `$C = (C^v)_{v \in \mathcal V}$` such that, for every `$I \subseteq \mathcal I$`, each `$C^v(I) \subseteq I \cap \mathcal I^v$` has `$|C^v(I)| \le q^v$`, and `$C^v(I) \cap C^{v'}(I) = \emptyset$` for distinct `$v, v'$`. It says who is chosen and through which category.
- Its _aggregate choice rule_ is `$\hat C(I) = \bigcup_{v \in \mathcal V} C^v(I)$`. In Lean, the aggregate is recorded with the tuple and constrained to equal this union.

The _over-and-above choice rule_, without horizontal reservations, gives the open positions to the individuals of `$I$` with the highest merit scores, up to `$q^o$` of them, and then, for each `$c \in \mathcal R$`, gives the category-`$c$` positions to the remaining members of `$c$` in `$I$` with the highest merit scores, up to `$q^c$` of them. Here “up to” means selecting exactly the minimum of the capacity and the number of candidates in the relevant pool, with every selected individual having strictly higher merit than every unselected candidate in that pool. Positions that members of reserve-eligible categories win on merit alone therefore do not count against their reserved positions.

## Expansion

Statement prerequisites:

None: the model uses only finite sets and real merit scores.

Proof prerequisites:

None: a definition has no proof.

## Sources

- Tayfun Sönmez and M. Bumin Yenmez, "Affirmative action in India via vertical, horizontal, and overlapping reservations", Econometrica 90 (2022), 1143–1176, Section 2 (the model), Section 2.1 (vertical reservations, Definition 1) and Section 2.2 (Definitions 2–4 and the over-and-above choice rule); read in the published article. <https://doi.org/10.3982/ECTA17788>
