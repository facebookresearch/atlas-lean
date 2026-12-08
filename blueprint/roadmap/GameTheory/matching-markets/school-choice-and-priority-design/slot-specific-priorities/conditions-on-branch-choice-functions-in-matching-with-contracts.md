# Conditions on branch choice functions in matching with contracts

Let `$X$` be a finite set of contracts, each contract `$x$` naming an agent `$i(x)$` and a branch `$b(x)$`, and write `$i(Y)$` for the set of agents named in `$Y \subseteq X$`. A _choice function_ of a branch `$b$` assigns to each `$Y \subseteq X$` a set `$C_b(Y) \subseteq Y \cap X_b$`. Write `$X_b$` for the set of contracts `$x$` with `$b(x) = b$`. The following conditions are required for all contracts `$z, z' \in X$` and sets `$Y, Y' \subseteq X$`.

- `$C_b$` is _substitutable_ if `$z \notin C_b(Y \cup \{z\})$` implies `$z \notin C_b(Y \cup \{z, z'\})$`.
- `$C_b$` is _unilaterally substitutable_ if the same implication holds whenever `$i(z) \notin i(Y)$`.
- `$C_b$` is _bilaterally substitutable_ if the same implication holds whenever `$i(z) \notin i(Y)$` and `$i(z') \notin i(Y)$`.
- `$C_b$` satisfies the _law of aggregate demand_ if `$Y \subseteq Y'$` implies `$|C_b(Y)| \le |C_b(Y')|$`.
- `$C_b$` satisfies _irrelevance of rejected contracts_ if `$z \notin C_b(Y \cup \{z\})$` implies `$C_b(Y) = C_b(Y \cup \{z\})$`.

## Expansion

Statement prerequisites:

None: the conditions use only finite sets of contracts and choice functions.

Proof prerequisites:

None: a definition has no proof.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Section 2.2, Definitions 1–4, and footnote 17. <https://doi.org/10.3982/TE1839>
