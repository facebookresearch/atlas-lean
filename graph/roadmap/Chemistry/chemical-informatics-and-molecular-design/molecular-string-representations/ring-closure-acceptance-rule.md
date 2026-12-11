# Ring-closure acceptance in a SELFIES derivation

A ring symbol does not add its bond when it is read: the candidate closure is queued and resolved after the string has been derived. A candidate whose ring atoms coincide, or whose budgets are exhausted, is dropped; the others are added at the largest order the reservation and both budgets allow.

Let a derivation of a $\nu$-admissible partial graph produce, in order, ring-closure candidates $(u_j, v_j, r_j)$ for $j = 1, \dots, r$, where $u_j$ is the left ring atom, $v_j$ the right (ring-initiating) atom and $r_j \in \{1,2,3\}$ the *reserved order* the derivation recorded when it read an ordinary, non-stereochemical ring symbol: $r_j = \min(d(\beta_j), i_j)$, the bond order of the symbol capped by the budget $i_j$ of the active attachment site at that moment. Candidates are resolved in creation order. Writing $m_1$ and $m_2$ for the bonds that $u_j$ and $v_j$ may still make in the graph as resolved so far:

- if $m_1 = 0$, or $m_2 = 0$, or $u_j = v_j$, the candidate is rejected;
- otherwise, if $u_j$ and $v_j$ are not yet joined, a bond of order

    $$
    d_0 = \min\big(r_j, m_1, m_2\big)
    $$

    is added;

- otherwise the existing bond, of order $d_1$, is promoted to $\min(3, d_1 + d_0)$.

The rule preserves $\nu$-admissibility. A new bond raises each endpoint's degree by $d_0 \le \min(m_1, m_2)$; a promotion raises both endpoints by $\min(3, d_1 + d_0) - d_1$, which is at most $d_0$ and so again within budget. The cap keeps orders in $\{1,2,3\}$, and the increment can be zero, as it is when $d_1 = 3$.

The reserved order matters, and the sources differ on it. The published prose writes the new bond as $\min(d(\beta_1), m_1, m_2)$, with the raw order of the symbol; the pinned release caps the order when the token is read and queues that capped value, which the fold then intersects with the endpoint capacities, as above. The two differ: for `[C][#C][C][C][=Ring1][Ring1][=Ring1][C]` the chain leaves residual capacities $(1,0,2,3)$, the first requested double reserves two and is rejected at the saturated second atom, and the second requested double reserves only one at a site with one bond left, so the pinned fold raises the existing single bond between the last two atoms to a double while the raw-order formula would raise it to a triple. Both bounds preserve admissibility, which is not evidence that they give the same graph. Two further hypotheses are part of the contract: the graph entering the resolution is $\nu$-admissible and carries at most one order per pair of atoms, and the budgets $m_1, m_2$ are recomputed after each resolved candidate. Deferral matters, since a closure that is admissible when its symbol is read can become inadmissible once later atoms of the chain spend the left ring atom's budget. The source specifies stereochemical ring symbols separately; they differ only in the bond characters written beside the ring tags.

## Depends on

- [Molecular graphs under valence constraints](molecular-graphs-under-valence-constraints.md)
- [The SELFIES chain-derivation grammar](selfies-derivation-grammar.md)
- [Branch and ring index encoding](branch-and-ring-index-encoding.md)

## Proof depends on

None.

## Expansion

A formal development models resolution as a fold over a candidate list carrying reserved orders, with the partially built graph as state, and proves the invariant $b(x) \le \nu(\mathrm{type}(x))$ for every vertex; the proof uses only $d_0 \le \min(m_1, m_2)$, so it holds for the published raw-order bound as well. A rejected candidate leaves the state unchanged. For a new bond the increment is $d_0 \le \min(m_1, m_2)$. For a promotion the increment is $\min(3, d_1 + d_0) - d_1 \le d_0 \le \min(m_1, m_2)$, which is the step the naive reading of the rule gets wrong, since the increment is not $d_0$ itself.

## Context

Graduate detail of the SELFIES specification: the step of the decoder that goes beyond context-free replacement, and the one the robustness statement of this chapter needs separately.

## Sources

- Alston Lo, Robert Pollice, AkshatKumar Nigam, Andrew D. White, Mario Krenn and Alán Aspuru-Guzik, *Recent advances in the Self-Referencing Embedded Strings (SELFIES) library*, Digital Discovery 2 (2023) 897–908, Section 3.5: “SELFIES postpones the creation of ring closures to a final post-processing step”, the candidates “are revisited in first-to-last order”, “If $m_1 = 0$ or $m_2 = 0$, we must reject the candidate”, rejection when “its left and right ring atoms are not distinct, to avoid unphysical self-loops”, the new bond, printed there with the raw symbol order as $d_0 = \min(d(\beta_1), m_1, m_2)$, and the promotion of an existing bond; Eq. (22) is the replacement that caps the order at the state when the symbol is read. DOI [10.1039/d3dd00044c](https://doi.org/10.1039/d3dd00044c), PMC10408573.
- The pinned release, `selfies` 2.1.1 (PyPI source distribution `selfies-2.1.1.tar.gz`, SHA-256 `d8066b47e746a6ca5111143e5365ffebbb56b0b244328a61dd4e344d0125f84b`): `selfies/decoder.py`, where the ring branch computes the queued order through `next_ring_state` and appends the candidate with it, and `_form_rings_bilocally`, which skips a candidate whose two atoms coincide, skips one whose endpoints have no free capacity, adds a bond of order `min(order, lfree, rfree)` for that queued order and otherwise raises an existing bond to `min(order + bond.order, 3)`; `selfies/grammar_rules.py`, `next_ring_state`, which returns `min(ring_type, state)` as the reserved order.
