# Label-indexed BPA equations

A label-indexed presentation of guarded basic process algebra (BPA) consists of a finite set of process variables and one equation for each variable $X$:

$$X \triangleq \sum_{a\in L_X} a\cdot u_{X,a}.$$

Here $L_X$ is a finite nonempty set of action labels. Each action in that set has a single continuation $u_{X,a}$, a finite word of process variables, possibly the empty word $\varepsilon$. A process in this presentation is such a finite word.

## Depends on

None.

## Proof depends on

None.

## Sources

- H. DeYoung, A. Mordido, F. Pfenning and A. Das, [“Parametric Subtyping for Structural Parametric Polymorphism”](https://doi.org/10.1145/3632932), *Proc. ACM Program. Lang.* 8 (POPL), article 90 (2024), §2.3.1, displayed Greibach equations ([published text](https://www.cs.cmu.edu/~fp/papers/popl24.pdf)).
- J. F. Groote and H. Hüttel, [“Undecidable Equivalences for Basic Process Algebra”](https://doi.org/10.1006/inco.1994.1101), *Information and Computation* 115 (1994), 354–371, §2.2, the simple-grammar restriction (numbering of the [authors’ manuscript](https://www.lfcs.inf.ed.ac.uk/reports/91/ECS-LFCS-91-169/ECS-LFCS-91-169.ps)).
