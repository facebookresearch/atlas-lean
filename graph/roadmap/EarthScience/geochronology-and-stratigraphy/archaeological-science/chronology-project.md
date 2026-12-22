# Reconcile competing relative chronologies

A stratigraphic section can support more than one history of deposition. The question is not which ordering a sorting program returns first. It is which comparisons would still hold if the program broke every tie differently.

Use the [context graph](context-graph.md), with older-to-younger arrows. Let the graph be finite and acyclic. A **compatible order** lists all registered contexts exactly once, earliest first, with each arrow pointing forward. For distinct contexts $u$ and $v$, **$u$ comes before $v$ in every compatible order if and only if a positive-length directed path runs from $u$ to $v$.**

## Testing a pair

A path certifies a forced comparison: every step moves forward in every compatible list. Conversely, if there is no path from $u$ to $v$, adjoining the arrow $v\to u$ cannot create a cycle: any new cycle would have to return along an old path from $u$ to $v$. The augmented graph therefore has a [topological order](../../../GraphTheory/directed-graphs/directed-acyclic-graphs/directed-acyclic-graphs-and-topological-orders/exists-is-topological-order.md). It respects every original arrow and places $v$ first **of the pair**. If neither context reaches the other, run this construction twice on separate copies, once for each arrow direction. The two orders witness ambiguity about that pair, not necessarily about every incomparable pair at once. The extra arrows are tests, never new field observations.

## A published observation table

Use the `hm` [context register](https://github.com/tsdye/harris-matrix/blob/9229fa7dfbfbfe23035ccfda8d89345d750e003f/examples/fig-12-chronology/contexts.csv) and [observations](https://github.com/tsdye/harris-matrix/blob/9229fa7dfbfbfe23035ccfda8d89345d750e003f/examples/fig-12-chronology/observations.csv) for its [adaptation of Harris’s Figure 12](https://www.tsdye.online/harris-matrix/example-projects/). This is a published **illustrative section**, not an excavated site dataset. Labels 10–18 belong to interfaces in the adaptation; do not look for those labels in the original figure. Use the 19 register labels and 26 observation rows only; do not use the phase and period columns or inferred correlations. Each row is labeled `younger,older,url`. For example, `3,6,` gives the arrow 6 → 3. Write NG for “Natural ground.”

**Try it first.** Must deposit 3 come before deposit 4? Must interface 6 come before interface 12? Save the rows you used separately from the comparisons you inferred.

The two lists below respect all 26 observations. They differ only in the order of deposits 3 and 4:

- **3 before 4:** NG, 18, 9, 15, 7, 11, 16, 8, 6, 5, 2, 14, 17, **3, 4**, 12, 13, 1, 10.
- **4 before 3:** NG, 18, 9, 15, 7, 11, 16, 8, 6, 5, 2, 14, 17, **4, 3**, 12, 13, 1, 10.

Neither deposit is forced before the other. By contrast, 6 → 3 → 12 forces 6 before 12 without a direct observation between them. Across the whole register, **137 of 171 unordered pairs** have a forced direction and **34 are incomparable**. For example, 7 precedes 8 in *both displayed lists* but is not forced before 8: neither reaches the other. The project separately [records 7 and 8 as parts of a once-whole context](https://github.com/tsdye/harris-matrix/blob/9229fa7dfbfbfe23035ccfda8d89345d750e003f/examples/fig-12-chronology/inferences.csv). Accepting that correlation would change the units being ordered, not add a precedence between them. Agreement of two lists does not replace the reachability test.

## Reproduce the report

Download the two linked CSV files into the same directory. This Python example prints all forced pairs, not just their count. The witness construction uses identifier order only to choose among available contexts; that choice is not evidence.

```python
import csv
from graphlib import TopologicalSorter

with open("contexts.csv", newline="") as src:
    vertices = [row["label"] for row in csv.DictReader(src)]
with open("observations.csv", newline="") as src:
    edges = {(row["older"], row["younger"]) for row in csv.DictReader(src)}
assert len(set(vertices)) == len(vertices) == 19 and len(edges) == 26
assert all(a in vertices and b in vertices and a != b for a, b in edges)

def key(v):
    return 0 if v == "Natural ground" else int(v)

def predecessors(arrows):
    pred = {v: set() for v in vertices}
    for a, b in arrows:
        pred[b].add(a)
    return pred

pred = predecessors(edges)
anc = {v: set() for v in vertices}
for v in TopologicalSorter(pred).static_order():
    for p in pred[v]:
        anc[v].add(p)
        anc[v].update(anc[p])
for v in sorted(vertices, key=key):
    print(v, "must follow", sorted(anc[v], key=key))
assert sum(map(len, anc.values())) == 137
assert "6" in anc["12"] and "3" not in anc["4"] and "4" not in anc["3"]

def witness(earlier, later):
    pred = predecessors(edges | {(earlier, later)})
    order = []
    while pred:
        v = min((v for v in pred if not pred[v]), key=key)
        order.append(v)
        del pred[v]
        for parents in pred.values():
            parents.discard(v)
    return order

for first, second in [("3", "4"), ("4", "3")]:
    order = witness(first, second)
    assert set(order) == set(vertices) and len(order) == len(vertices)
    assert all(order.index(a) < order.index(b) for a, b in edges | {(first, second)})
    print("earliest first:", ", ".join(order))
```

**Reconciliation note.** A proposed 12 → 6 observation contradicts both recorded paths from 6 to 12: 6 → 3 → 12 and 6 → 5 → 17 → 3 → 12. Flag the proposed record and the five distinct records on those paths for inspection. Removing 6 → 3 alone would still leave a cycle. A similar pottery mix in 3 and 4 is not a contact; a date on reused material from either deposit is not the deposit’s date. Neither incomparability nor equal height on a drawing proves contemporaneity. Submit the two witnesses, the forced-pair report and a note on what new field or sample evidence could distinguish the alternatives. No calendar date or elapsed time follows from this graph.

## Sources

- E. Lehman, F. T. Leighton and A. R. Meyer, *Mathematics for Computer Science* (2015), [§9.5.1, Definition 9.5.2 and Theorem 9.5.4](https://openlearninglibrary.mit.edu/assets/courseware/v1/ec6730f747b31e019f98b20842f6f064/asset-v1:OCW+6.042J+2T2019+type@asset+block/MIT6_042JS15_Session17.pdf). The two-arrow test above applies the finite-DAG existence theorem separately to each augmented graph.
- T. S. Dye and C. E. Buck, [“Archaeological sequence diagrams and Bayesian chronological models,” “Observed Stratigraphic Relationships” and “Parts of Once-Whole Contexts”](https://eprints.whiterose.ac.uk/id/eprint/90295/1/accepted_paper.pdf): the distinction between observations and inferred correlations. The counts here are calculated from the linked teaching files.
