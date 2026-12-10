# Trap spaces do not depend on the update scheme

This page asks whether the trap spaces of a Boolean network change when the rule that updates its variables changes, for example from asynchronous to synchronous update.

Let $f = (f_1, \dots, f_N) : \{0,1\}^N \to \{0,1\}^N$ be a Boolean network. An **update scheme** sets the state transition graph (STG) on the $2^N$ states. Under **asynchronous update**, the STG has an edge from $x$ to the state obtained by replacing $x_i$ by $f_i(x)$, for each $i$ with $f_i(x) \ne x_i$. Under **synchronous update**, the successor of $x$ is obtained by applying all update functions to $x$ in one step, so it is $f(x)$.

A **subspace** is a subcube $\{x : x_i = c_i \text{ for } i \in I\}$ with the coordinates $i$ in a set $I \subseteq \{1, \dots, N\}$ fixed to values $c_i \in \{0,1\}$ and the rest free (written e.g. $10{*}{*}$). A **trap space** is a subspace that no transition leaves.

**Theorem.** Trap spaces depend only on $f$, not on the update scheme.

## Expansion

This holds because the condition that no transition leaves a subcube only requires $f_i(x) = c_i$ for every fixed coordinate $i$ and every $x$ in the subcube, a property of $f$ alone.

## Sources

- S. Pastva, K. H. Park, O. Huvar, J. C. Rozum, R. Albert, "An open problem: Why are motif-avoidant attractors so rare in asynchronous Boolean networks?", *Journal of Mathematical Biology* (2025), Preliminaries (trap spaces), <https://doi.org/10.1007/s00285-025-02235-8> (PMC12162798).
