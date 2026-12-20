# A fresh final action tests completed-language inclusion

Let $p,q$ be deterministic normed BPA processes: each action has at most one successor at each reachable state and every variable of their presentations can terminate. Take an action $b$ not in either presentation. Write $p\,b$ for $p$ followed sequentially by the process that performs $b$ once and terminates, and likewise for $q\,b$. Then

$$L(p)\subseteq L(q)\quad\Longleftrightarrow\quad p\,b\preceq q\,b.$$

Here $L$ denotes completed language and $\preceq$ is the is-simulated-by relation.

## Depends on

- [Completed language of a BPA process](completed-language.md)
- [Simulation between BPA process words](process-simulation.md)

## Proof depends on

None.

## Sources

- J. F. Groote and H. Hüttel, [“Undecidable Equivalences for Basic Process Algebra”](https://doi.org/10.1006/inco.1994.1101), *Information and Computation* 115 (1994), 354–371, proof of Theorem 3.2 (numbering of the [authors’ manuscript](https://www.lfcs.inf.ed.ac.uk/reports/91/ECS-LFCS-91-169/ECS-LFCS-91-169.ps)).
