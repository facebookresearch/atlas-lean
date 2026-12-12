# Cuckoo insertion succeeds without rehashing with high probability

Fix $\varepsilon > 0$ and let $r = \lceil (1 + \varepsilon) n \rceil$. Pagh and Rodler show that for any $n$ distinct keys, fixed independently of the choice of hash functions (the oblivious-adversary assumption), and $h_1, h_2$ independent and uniformly random into $\{0, \dots, r - 1\}$, inserting the keys one at a time into an empty cuckoo hash table of two tables of $r$ cells succeeds — needs no rehash — with probability $1 - O(1/n)$, the constant depending on $\varepsilon$, as $n \to \infty$; an insertion whose eviction loop runs for more than a bound on the order of $\log n$ iterations is treated as a failure requiring a rehash. Several later expositions restate the same fact through a *cuckoo graph* (vertices the cells, edges the keys) and its cycle structure: insertion fails exactly when the key's connected component of that graph gains more than one cycle.

## Depends on

- [Cuckoo hash table](cuckoo-hashing.md).
- [Empty cuckoo hash table](empty.md).
- [Cuckoo hash insertion](insert.md) and its eviction loop, [Cuckoo eviction loop](insert-aux.md): the statement bounds the probability that this procedure, run from the empty table, succeeds.

## Proof depends on

- Finite multigraphs (the cuckoo graph has parallel edges, so it is not a simple graph), connected components and cycle counts.
- The classical random-graph bound behind the probability claim: no connected component of the cuckoo graph gains more than one cycle, except with probability $O(1/n)$.

## Expansion

This page becomes ready once each of the following has its own page with a source that settles it:

- A restatement matching `Cslib.Algorithms.Lean.CuckooHashing.insert`'s fuel-bounded eviction loop, not the idealized unbounded procedure: for a fuel bound at least Pagh and Rodler's loop-iteration cap $\mathrm{MaxLoop} = \lceil 3\log_{1+\varepsilon} r\rceil$ (check the factor of two against `insertAux`, which spends one unit of fuel per placement, against Pagh and Rodler's loop, which makes two placements per iteration), inserting the $n$ keys one at a time into the empty table succeeds every time with probability at least $1 - C_\varepsilon/n$. Pagh and Rodler, "Cuckoo hashing", *Journal of Algorithms* 51(2):122–144, 2004, Section 2.3, settles this.
- If the cycle-counting reformulation above is wanted too, as a separate page: a definition of the cuckoo graph, and the random-graph bound that no connected component gains more than one cycle except with probability $O(1/n)$. Each needs its own settling source; Devroye and Morin, "Cuckoo hashing: further analysis", *Information Processing Letters* 86(4):215–219, 2003, is an unchecked candidate for the deterministic equivalence between insertion failure and a multi-cycle component.
- The dictionary and ordered-set abstract data types are not a prerequisite of either: a cuckoo hash table is a finite-map implementation, not an ordered set, and the statement needs neither ADT's specification.

## Sources

- R. Pagh and F. F. Rodler, "Cuckoo hashing", *Journal of Algorithms* 51(2):122–144, 2004, Section 2.3 ("Concluding the Analysis"): "the probability that any given insertion causes a rehash is O(1/n²). In particular, the n insertions performed during a rehash all succeed (i.e., cause no further rehash) with probability 1 − O(1/n)." (the bound this page states, for the sequence-based bounded procedure of that section), <https://doi.org/10.1016/j.jalgor.2003.12.002>.
