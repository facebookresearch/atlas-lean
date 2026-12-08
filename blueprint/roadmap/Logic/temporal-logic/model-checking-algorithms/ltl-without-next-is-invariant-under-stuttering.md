# LTL without next is invariant under stuttering

Let $u$ and $v$ be infinite words over any set of symbols, with a valuation that says which atomic propositions hold at each symbol. The words are *stutter equivalent* if there are a sequence $A_0, A_1, \dots$ of sets of atomic propositions and cut points $0 = c_0 < c_1 < \cdots$ for $u$ and $0 = d_0 < d_1 < \cdots$ for $v$ such that, for every $k$, exactly the propositions in $A_k$ hold at every position of the block $[c_k, c_{k+1})$ of $u$ and at every position of the block $[d_k, d_{k+1})$ of $v$. Blocks are finite and nonempty, adjacent blocks may carry the same set, and an eventually constant word is included. If $u$ and $v$ are stutter equivalent, then they satisfy the same LTL formulas that do not use the next operator $\mathbf{X}$. Words over $2^{AP}$ are the instance in which a proposition holds at a letter when it belongs to the letter.

## Sources

- C. Baier and J.-P. Katoen, *Principles of Model Checking*, MIT Press, 2008, Section 7.7
- J.-P. Katoen, *Model Checking*, Lecture 17: Partial-order reduction, RWTH Aachen University, 2019, "Stutter equivalence", <https://moves.rwth-aachen.de/wp-content/uploads/WS1920/MC/mc2019_handout_lec17.pdf>
- A. Kučera and J. Strejček, "The stuttering principle revisited: on the expressiveness of nested X and U operators in the logic LTL", *CSL 2002*, LNCS 2471, Springer, 2002, Section 2, <https://www.fi.muni.cz/usr/kucera/papers/csl02.pdf>
- L. Lamport, "What good is temporal logic?", *Information Processing 83*, North-Holland, 1983
