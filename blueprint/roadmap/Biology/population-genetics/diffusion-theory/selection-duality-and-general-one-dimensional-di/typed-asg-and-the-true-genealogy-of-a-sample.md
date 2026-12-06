# Typed ancestral selection graph and the true genealogy of a sample

Let the [ancestral selection graph](ancestral-selection-graph-of-a-sample.md) of a sample of $n$ individuals taken at time $t > 0$ be constructed backward to time $0$, with its mutation marks, and let $x \in [0, 1]$ be the frequency of the beneficial type $0$ at time $0$. Types are assigned to its lines on $[0, t]$ as follows. The lines present at time $0$ receive independent types, each $0$ with probability $x$ and $1$ with probability $1 - x$, independently of the graph. The types are then propagated forward in time: a line takes type $j$ at each mutation mark to type $j$; at a coalescence event, read forward, the two lines that leave it both take the type of the line that enters it; at a branching event, read forward, the incoming and the continuing branch meet, and with fecundity selection the incoming branch is the parent if it has type $0$ and the continuing branch is the parent otherwise, while with viability selection the continuing branch is the parent if it has type $0$ and the incoming branch otherwise; the line that leaves the event, the descendant, takes the type of the parent. Removing, at every branching event, the branch that is not the parent leaves the true genealogy of the sample: the lines of the graph that are ancestral to some sampled individual.

## Depends on

- [Ancestral selection graph of a sample](ancestral-selection-graph-of-a-sample.md)

## Remarks

The rule at a branching event is the one of the [graphical representation](two-type-moran-model-graphical-representation.md): with fecundity selection a selective arrow is used when its tail has type $0$, and with viability selection when its tip has type $1$. Under either reading the descendant has type $1$ exactly when both branches have type $1$. Different type assignments at time $0$ can give different true genealogies, and different ones can give the same type to a sampled individual.

## Sources

- E. Baake and A. Wakolbinger, *Lines of descent under selection*, J. Stat. Phys. 172 (2018), 156–174, <https://doi.org/10.1007/s10955-017-1921-9>, Section 3 and Figs. 3–4 (the pecking order of the incoming and continuing branches under fecundity and viability selection, the remark that the descendant has type $1$ if and only if both potential parents have type $1$, the independent types with weights $(x, 1 - x)$ at time $0$, their forward propagation through the mutation events, and the removal of the non-ancestral branches). Section, figure and page numbers as in the preprint arXiv:1710.08209v1, pp. 7–9, which was read.
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008), <https://doi.org/10.1007/978-0-387-78168-6>, §6.1.4, pp. 199–200 and Fig. 6.2: the branches of a selective event can be used only by the favoured type, and the actual genealogy depends on the types. Read in the author's copy of the second edition, <https://www.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf>, whose chapter page ranges agree with the published edition (Chapter 6, pp. 191–247).
