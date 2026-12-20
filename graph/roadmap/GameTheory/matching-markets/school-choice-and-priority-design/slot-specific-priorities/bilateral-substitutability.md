# Bilateral substitutability of a branch choice function

Let $C_b$ be a branch's [choice function](conditions-on-branch-choice-functions-in-matching-with-contracts.md) on a finite set $X$ of contracts. Write $i(x)$ for the agent named by contract $x$ and $i(Y)$ for the [agents named in $Y$](agents-in-contracts.md). The choice function is *bilaterally substitutable* if, for every $Y \subseteq X$ and all $z,z' \in X$ with $i(z) \notin i(Y)$ and $i(z') \notin i(Y)$,

$$
z \notin C_b(Y \cup \{z\}) \;\Longrightarrow\; z \notin C_b(Y \cup \{z,z'\}).
$$

The agents of $z$ and $z'$ need not be distinct.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Section 2.2, Definitions 1–4, and footnote 17. <https://doi.org/10.3982/TE1839>
