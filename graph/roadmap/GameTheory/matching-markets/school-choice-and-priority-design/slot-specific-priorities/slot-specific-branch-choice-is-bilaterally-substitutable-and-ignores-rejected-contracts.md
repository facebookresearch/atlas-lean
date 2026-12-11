# Slot-specific branch choice is bilaterally substitutable and ignores rejected contracts

In [matching with slot-specific priorities](matching-with-slot-specific-priorities.md), every branch choice function $C_b$ satisfies irrelevance of rejected contracts and is bilaterally substitutable, in the sense of [the conditions on branch choice functions](conditions-on-branch-choice-functions-in-matching-with-contracts.md).

## Depends on

- [Matching with slot-specific priorities](matching-with-slot-specific-priorities.md)
- [Conditions on branch choice functions in matching with contracts](conditions-on-branch-choice-functions-in-matching-with-contracts.md)

## Proof depends on

None beyond the statement prerequisites.

Write $s^1, \dots, s^q$ for the slots of $b$ in order of precedence. In the computation of $C_b(Z)$, let $c_\ell(Z)$ be the contract, possibly null, taken by $s^\ell$, and $H_\ell(Z)$ the set of real contracts taken by $s^1, \dots, s^\ell$. Slot $s^\ell$ takes the best element, under its priority, of its null contract together with the contracts of $Z \cap X_b$ whose agents are not in $i(H_{\ell-1}(Z))$.

*Irrelevance of rejected contracts.* Let $z' \notin C_b(Y \cup \{z'\})$. By induction on $\ell$, the slots take the same contracts from $Y \cup \{z'\}$ and from $Y$.

- If $s^1, \dots, s^{\ell-1}$ agree, the two available sets for $s^\ell$ differ at most by $z'$.
- The slot does not take $z'$, so its choice is the same in both.
- Hence $C_b(Y) = C_b(Y \cup \{z'\})$. Applied to $Y \cup \{z\}$ in place of $Y$, this is the stated condition.

*Bilateral substitutability.* Let $i(z), i(z') \notin i(Y)$ and $z \notin C_b(Y \cup \{z\})$, and suppose $z \in C_b(Y \cup \{z, z'\})$.

- By irrelevance of rejected contracts, $z' \in C_b(Y \cup \{z, z'\})$, since otherwise this set would equal $C_b(Y \cup \{z\})$. As a branch takes at most one contract of each agent, $i(z) \ne i(z')$.
- Write $c'_\ell = c_\ell(Y \cup \{z, z'\})$ and $c_\ell = c_\ell(Y \cup \{z\})$, and $H'_\ell, H_\ell$ for the corresponding sets.
- By induction on $\ell$: $c'_\ell$ has weakly higher priority than $c_\ell$ at $s^\ell$, and $i(H'_\ell) \subseteq i(H_\ell) \cup \{i(z')\}$.
    - The set $Y \cup \{z\}$ has no contract of $i(z')$. So, by the inclusion for $\ell - 1$, every contract available to $s^\ell$ from $Y \cup \{z\}$ is also available from $Y \cup \{z, z'\}$. Hence $c'_\ell$ is at least as good as $c_\ell$.
    - If $c'_\ell$ is real, differs from $z'$, and its agent is not in $i(H_{\ell-1})$, then $c'_\ell$ was available in the smaller computation, so $c'_\ell = c_\ell$. Otherwise its agent is $i(z')$ or already in $i(H_{\ell-1})$. Either way the inclusion persists.
- As $z \notin C_b(Y \cup \{z\})$ and no other contract of $i(z)$ lies in $Y \cup \{z\}$, $z$ is available to every slot in that computation. So every $c_\ell$ ranks strictly above $z$ at $s^\ell$. Then every $c'_\ell$ ranks strictly above $z$ too, and $z \notin C_b(Y \cup \{z, z'\})$, a contradiction.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Section 2.2, Lemma 1, and Appendix, Lemma A.1 and the proof of Lemma 1. <https://doi.org/10.3982/TE1839>
