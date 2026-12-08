# Cadet branching with price responsiveness schemes

A finite set `$I$` of cadets seek positions at a finite set `$B$` of branches; branch `$b$` has `$q^b$` identical positions. There is a finite set of prices `$T = \{t^0, t^1, \dots, t^h\} \subset \mathbb R_+$` with `$t^0 < t^1 < \dots < t^h$`; `$t^0$` is the base price and `$T^+ = T \setminus \{t^0\}$` the set of increased prices. At most `$q^b_f \in [0, q^b]$` positions of branch `$b$`, the _flexible-price_ positions, may be assigned at an increased price. Each cadet `$i$` has a strict preference `$\succ_i$`, a linear order on `$(B \times T) \cup \{\varnothing\}$`, with `$\varnothing$` meaning unmatched, that prefers a cheaper position at the same branch: `$t < t'$` implies `$(b, t) \succ_i (b, t')$`; `$\mathcal P$` is the set of such orders. Each branch `$b$` has a _baseline priority order_ `$\pi^b$`, a linear order on `$I$`.

A _price responsiveness scheme_ at `$b$` is a linear order `$\omega^b$` on `$I \times T$` such that `$(i, t) \mathrel{\omega^b} (j, t)$` if and only if `$i \mathrel{\pi^b} j$`, for all cadets `$i, j$` and prices `$t$`, and `$(i, t') \mathrel{\omega^b} (i, t)$` whenever `$t < t'$`.

A _contract_ `$x = (i, b, t)$` has cadet `$i(x)$`, branch `$b(x)$` and price `$t(x)$`. An _allocation_ is a set `$X$` of contracts with at most one contract per cadet, at most `$q^b$` contracts with branch `$b$`, and at most `$q^b_f$` contracts with branch `$b$` and a price in `$T^+$`. The _assignment_ `$X_i$` of cadet `$i$` is `$(b, t)$` if `$(i, b, t) \in X$` and `$\varnothing$` otherwise. A _mechanism_ has a message space `$\mathcal S_i$` for each cadet and an outcome function selecting an allocation for each message profile; it is _direct_ if `$\mathcal S_i = \mathcal P$`. An allocation `$X$` satisfies:

- _individual rationality_ if `$X_i \succeq_i \varnothing$` for every cadet;
- _nonwastefulness_ if, whenever branch `$b$` has fewer than `$q^b$` contracts in `$X$` and cadet `$i$` is unmatched, `$\varnothing \succ_i (b, t^0)$`;
- _no priority reversal_ if, whenever `$X_j$` is at branch `$b$` and `$X_j \succ_i X_i$`, `$j \mathrel{\pi^b} i$`.

Let `$X_i = (b, t)$`. A cadet `$j \ne i$` has a _legitimate claim for a price-reduced version_ of `$X_i$` if some `$t' < t$` has `$(b, t') \succ_j X_j$` and `$(j, t') \mathrel{\omega^b} (i, t)$`. If `$t \ne t^h$`, `$j$` has a _legitimate claim for a price-elevated version_ of `$X_i$` if some `$t' > t$` has `$(b, t') \succ_j X_j$` and `$(j, t') \mathrel{\omega^b} (i, t)$`, and `$X$` has fewer than `$q^b_f$` contracts with branch `$b$` at an increased price. `$X$` _respects the price responsiveness scheme_ if no cadet has a legitimate claim of either kind on another cadet's assignment. A mechanism has one of these properties if every allocation it selects has it. A direct mechanism `$\varphi$` is _strategy-proof_ if `$\varphi_i(\succ) \succeq_i \varphi_i(\succ_{-i}, \succ'_i)$` for every profile, cadet `$i$` and report `$\succ'_i \in \mathcal P$`.

## Expansion

Statement prerequisites:

None: the model uses only finite sets, linear orders and real numbers.

Proof prerequisites:

None: a definition has no proof.

## Sources

- Kyle Greenberg, Parag A. Pathak and Tayfun Sönmez, "Redesigning the US Army's branching process: A case study in minimalist market design", American Economic Review 114 (2024), 1070–1106, Section II.A–II.D, Definitions 1–7. <https://doi.org/10.1257/aer.20211743>
