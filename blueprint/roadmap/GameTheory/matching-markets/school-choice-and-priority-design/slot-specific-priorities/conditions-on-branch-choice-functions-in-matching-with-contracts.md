# Conditions on branch choice functions in matching with contracts

Let $X$ be a finite set of contracts, each contract $x$ naming an agent $i(x)$ and a branch $b(x)$, and write $i(Y)$ for the set of agents named in $Y \subseteq X$. A *choice function* of a branch $b$ assigns to each $Y \subseteq X$ a set $C_b(Y) \subseteq Y \cap X_b$. The following conditions are required for all contracts $z, z' \in X$ and sets $Y, Y' \subseteq X$.

- $C_b$ is *substitutable* if $z \notin C_b(Y \cup \{z\})$ implies $z \notin C_b(Y \cup \{z, z'\})$.
- $C_b$ is *unilaterally substitutable* if the same implication holds whenever $i(z) \notin i(Y)$.
- $C_b$ is *bilaterally substitutable* if the same implication holds whenever $i(z) \notin i(Y)$ and $i(z') \notin i(Y)$.
- $C_b$ satisfies the *law of aggregate demand* if $Y \subseteq Y'$ implies $|C_b(Y)| \le |C_b(Y')|$.
- $C_b$ satisfies *irrelevance of rejected contracts* if $z \notin C_b(Y \cup \{z\})$ implies $C_b(Y) = C_b(Y \cup \{z\})$.

Each of the three substitutability conditions implies the next one.

## Depends on

None: the conditions use only finite sets of contracts and choice functions.

## Proof depends on

None: a definition has no proof.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Section 2.2, Definitions 1–4, and footnote 17. <https://doi.org/10.3982/TE1839>
