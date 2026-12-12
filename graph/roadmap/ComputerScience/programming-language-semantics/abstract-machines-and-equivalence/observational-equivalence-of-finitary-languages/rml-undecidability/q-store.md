# Q-stores and their two operations

A Q-store over a finite alphabet $\Sigma$ has entries numbered $0,\ldots,n$. Each entry has a symbol and two flags, **accessed** and **marked**. In the empty store $n=0$ and entry $0$ contains a dummy symbol; it is accessed but unmarked. The only operations are:

- $\operatorname{ADD}(a)$, for $a\in\Sigma$, appends entry $n+1$ with symbol $a$ and both flags unset. It leaves all earlier entries unchanged.
- $\operatorname{FETCH}$ chooses indices $0\le j<i\le n$ such that entry $i$ is unaccessed and entry $j$ is accessed but unmarked. It returns the symbol at $i$, sets the accessed flag at $i$ and the marked flag at $j$, and changes nothing else. Any eligible pair may be chosen; there is no successful fetch if none exists.

A fetch does not delete an entry. In particular, an accessed entry can later supply the mark required by another fetch.

## Depends on

None (definition on a finite indexed store).

## Proof depends on

None (definition).

## Sources

- A. S. Murawski, [“Functions with local state: Regularity and undecidability”](https://doi.org/10.1016/j.tcs.2004.12.036), *Theoretical Computer Science* 338 (2005), Section 6.1, definition of a Q-store and its ADD and FETCH operations.
- C. Cotton-Barratt, D. Hopkins, A. S. Murawski and C.-H. L. Ong, [“Fragments of ML Decidable by Nested Data Class Memory Automata”](https://doi.org/10.1007/978-3-662-46678-0_16), [extended version, Appendix C.1, Definition 3](https://arxiv.org/pdf/1501.04511v1).
