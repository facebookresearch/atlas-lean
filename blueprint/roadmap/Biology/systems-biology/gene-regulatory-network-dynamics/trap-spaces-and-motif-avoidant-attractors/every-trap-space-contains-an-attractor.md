# Every trap space contains an attractor

This page asks whether the inescapable subcubes of an asynchronous Boolean network, its trap spaces, always hold some long-term behaviour of the dynamics, that is, an attractor.

Let $f = (f_1, \dots, f_N) : \{0,1\}^N \to \{0,1\}^N$ be a Boolean network. Under **asynchronous update**, the state transition graph (STG) has an edge from $x$ to the state obtained by replacing $x_i$ by $f_i(x)$, for each $i$ with $f_i(x) \ne x_i$. An **attractor** is a terminal strongly connected component of the STG (a minimal trap set).

A **subspace** is a subcube $\{x : x_i = c_i \text{ for } i \in I\}$ with some coordinates fixed and the rest free (written e.g. $10{*}{*}$). A **trap space** is a subspace that no transition leaves; a **minimal trap space** contains no smaller trap space.

**Lemma.** Every trap space contains at least one attractor; in particular each minimal trap space contains an attractor.

## Expansion

This follows because a trap space is a closed set of the finite STG, so any terminal strongly connected component reachable inside it stays inside it.

## Sources

- S. Pastva, K. H. Park, O. Huvar, J. C. Rozum, R. Albert, "An open problem: Why are motif-avoidant attractors so rare in asynchronous Boolean networks?", *Journal of Mathematical Biology* (2025), Preliminaries (trap spaces and attractors), <https://doi.org/10.1007/s00285-025-02235-8> (PMC12162798).
