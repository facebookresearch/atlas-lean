# MAA's least subspace is not a minimal trap space

This page asks what the least (smallest) subspace containing a motif-avoidant attractor (MAA) of an asynchronous Boolean network can look like, and how it relates to the minimal trap spaces of the network.

Let $f = (f_1, \dots, f_N) : \{0,1\}^N \to \{0,1\}^N$ be a Boolean network. Under **asynchronous update**, the state transition graph (STG) has an edge from $x$ to the state obtained by replacing $x_i$ by $f_i(x)$, for each $i$ with $f_i(x) \ne x_i$. An **attractor** is a terminal strongly connected component of the STG (a minimal trap set): a **point attractor** if it is a single state, a **complex attractor** otherwise.

A **subspace** is a subcube $\{x : x_i = c_i \text{ for } i \in I\}$ with some coordinates fixed and the rest free (written e.g. $10{*}{*}$). The smallest subspace containing a set of states fixes exactly the coordinates that are constant on that set. A **trap space** is a subspace that no transition leaves; a **minimal trap space** contains no smaller trap space. An attractor contained in no minimal trap space is **motif-avoidant** (MAA).

**Lemma.** For an MAA, the smallest subspace containing it is not a minimal trap space: either it is not a trap space (some state of it has a transition leaving it), or it contains a minimal trap space disjoint from the attractor.

## Expansion

MAAs exist because asynchronous dynamics can circulate in a region from which a trap space is combinatorially reachable as a subcube but not dynamically reachable, the required update order never occurring; the smallest example is a two-variable network with an oscillating attractor beside a fixed-point trap space.

## Sources

- S. Pastva, K. H. Park, O. Huvar, J. C. Rozum, R. Albert, "An open problem: Why are motif-avoidant attractors so rare in asynchronous Boolean networks?", *Journal of Mathematical Biology* (2025), Preliminaries (motif-avoidant attractors), <https://doi.org/10.1007/s00285-025-02235-8> (PMC12162798).
