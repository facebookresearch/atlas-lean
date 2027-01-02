# Cuckoo insertion succeeds without rehashing with high probability

Fix $\varepsilon > 0$ and let $r = \lceil (1 + \varepsilon) n \rceil$. Pagh and Rodler show that for any $n$ distinct keys, fixed independently of the choice of hash functions (the oblivious-adversary assumption), and $h_1, h_2$ independent and uniformly random into $\{0, \dots, r - 1\}$, inserting the keys one at a time into an empty cuckoo hash table of two tables of $r$ cells succeeds — needs no rehash — with probability $1 - O(1/n)$, the constant depending on $\varepsilon$, as $n \to \infty$; an insertion whose eviction loop runs for more than $\mathrm{MaxLoop} = \lceil 3\log_{1+\varepsilon} r\rceil$ iterations is treated as a failure requiring a rehash. One iteration can place two keys, while the eviction loop of the Lean procedure spends one unit of fuel per placement, so the statement transfers directly to that procedure with fuel at least $2\,\mathrm{MaxLoop}$.

## Depends on

- [Cuckoo hash table](cuckoo-hashing.md).
- [Empty cuckoo hash table](empty.md).
- [Cuckoo hash insertion](insert.md) and its eviction loop, [Cuckoo eviction loop](insert-aux.md): the statement bounds the probability that this procedure, run from the empty table with fuel at least $2\,\mathrm{MaxLoop}$, succeeds.

## Proof depends on

- The source's own argument: its bound (Lemma 1 and the displayed bounds of Section 2.3) on the probability that a run of nestless keys reaches the iteration cap without terminating.

## Expansion

This page becomes ready once the first of the following has its own page with a source that settles it; the second is optional, and the third is a note, not a requirement:

- A restatement matching `Cslib.Algorithms.Lean.CuckooHashing.insert`'s fuel-bounded eviction loop, not the idealized unbounded procedure: for a fuel bound at least $2\,\mathrm{MaxLoop}$, with Pagh and Rodler's loop-iteration cap $\mathrm{MaxLoop} = \lceil 3\log_{1+\varepsilon} r\rceil$ (`insertAux` spends one unit of fuel per placement, and one iteration of their loop can make two), inserting the $n$ keys one at a time into the empty table succeeds every time with probability at least $1 - C_\varepsilon/n$. Pagh and Rodler, "Cuckoo hashing", *Journal of Algorithms* 51(2):122–144, 2004, Section 2.3, settles this.
- The cycle-counting reformulation through the *cuckoo graph*, a separate, deterministic fact about the uncapped procedure only (it is false for the capped one above, which can fail on a long path with no second cycle): a definition of the graph, a page for the uncapped procedure, and the random-graph bound that no connected component gains more than one cycle except with probability $O(1/n)$. Devroye and Morin, "Cuckoo hashing: further analysis", *Information Processing Letters* 86(4):215–219, 2003, is an unchecked candidate source for the deterministic equivalence.
- The dictionary and ordered-set abstract data types are not a prerequisite of either route: a cuckoo hash table is a finite-map implementation, not an ordered set, and neither statement needs either ADT's specification.

## Sources

- R. Pagh and F. F. Rodler, "Cuckoo hashing", *Journal of Algorithms* 51(2):122–144, 2004, Section 2.3 ("Concluding the Analysis"), which bounds the probability that one insertion causes a rehash by $O_\varepsilon(n^{-2})$ and, by a union bound over the $n$ insertions, the probability that some insertion does by $O_\varepsilon(1/n)$ (the bound this page states, for the sequence-based bounded procedure of that section), <https://doi.org/10.1016/j.jalgor.2003.12.002>.
