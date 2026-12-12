# Matching with slot-specific priorities

There are a set `$I$` of agents, a set `$B$` of branches and a finite set `$X$` of contracts; each contract `$x$` is between an agent `$i(x)$` and a branch `$b(x)$`, and `$X_i$`, `$X_b$` denote the contracts of agent `$i$` and of branch `$b$`. Each agent `$i$` has a linear order `$P_i$` over `$X_i \cup \{\emptyset_i\}$`, where the null contract `$\emptyset_i$` means remaining unmatched; contracts ranked below `$\emptyset_i$` are unacceptable. Each branch `$b$` has a finite set `$S_b = \{s^1_b, \dots, s^{q_b}_b\}$` of slots, listed in its order of precedence, and each slot `$s$` has a linear priority order `$\Pi^s$` over `$X_b \cup \{\emptyset_s\}$`, with a null contract `$\emptyset_s$`.

Agents have unit demand: `$C_i(Y)$` is the `$P_i$`-best contract of `$Y \cap X_i$`, or `$\emptyset_i$` if none is acceptable. The choice `$C_b(Y)$` of branch `$b$` from `$Y \subseteq X$` is built slot by slot, in the order of precedence: slot `$s^\ell_b$` takes the `$\Pi^{s^\ell_b}$`-maximal element of `$Z_\ell \cup \{\emptyset_{s^\ell_b}\}$`, where `$Z_\ell$` is the set of contracts of `$Y \cap X_b$` whose agents differ from the agents of the real contracts taken by the earlier slots `$s^1_b, \dots, s^{\ell-1}_b$`; so a slot takes its null contract exactly when it ranks `$\emptyset_{s^\ell_b}$` above every contract of `$Z_\ell$`, in particular when `$Z_\ell$` is empty. `$C_b(Y)$` is the set of real contracts taken by the slots of `$b$`.

An _outcome_ is a set `$Y \subseteq X$` with at most one contract per agent and at most `$q_b$` contracts per branch. It is _stable_ if (i) `$C_i(Y) = Y_i$` for every agent and `$C_b(Y) = Y_b$` for every branch (individual rationality), and (ii) there are no branch `$b$` and set `$Z \ne C_b(Y)$` with `$Z = C_b(Y \cup Z)$` and `$Z_i = C_i(Y \cup Z)$` for every agent `$i$` with a contract in `$Z$` (no blocking).

## Expansion

Statement prerequisites:

None: the model uses only finite sets of contracts, linear orders and the choice rules defined here.

Proof prerequisites:

None: a definition has no proof.

## Sources

- Scott Duke Kominers and Tayfun Sönmez, "Matching with slot-specific priorities: Theory", Theoretical Economics 11 (2016), 683–710, Section 2. <https://doi.org/10.3982/TE1839>
