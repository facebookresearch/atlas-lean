# Simulation between BPA process words

For BPA process words, $p\preceq q$ means that $q$ simulates $p$. It is the largest relation $R$ such that, for every $(p,q)\in R$, label $a$ and step $p\xrightarrow{a}p'$, some $q'$ satisfies $q\xrightarrow{a}q'$ and $(p',q')\in R$. There is no requirement that $q$ stop when $p$ stops.

## Depends on

- [One step of a label-indexed BPA process](process-step.md)
- [Greatest fixed point of a monotone map](../../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md)

## Proof depends on

None.

## Sources

- H. DeYoung, A. Mordido, F. Pfenning and A. Das, [“Parametric Subtyping for Structural Parametric Polymorphism”](https://doi.org/10.1145/3632932), *Proc. ACM Program. Lang.* 8 (POPL), article 90 (2024), §2.3.1 ([published text](https://www.cs.cmu.edu/~fp/papers/popl24.pdf)).
- J. F. Groote and H. Hüttel, [“Undecidable Equivalences for Basic Process Algebra”](https://doi.org/10.1006/inco.1994.1101), *Information and Computation* 115 (1994), 354–371, Definition 3.1 (numbering of the [authors’ manuscript](https://www.lfcs.inf.ed.ac.uk/reports/91/ECS-LFCS-91-169/ECS-LFCS-91-169.ps)).
