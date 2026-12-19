# One step of a label-indexed BPA process

Fix label-indexed BPA equations. A transition $p\xrightarrow{a}p'$ on process words holds exactly when $p=Xq$ starts with a variable $X$, its equation has an alternative labeled $a$ with continuation $u_{X,a}$, and $p'=u_{X,a}q$. Juxtaposition concatenates words, so the suffix $q$ is left unchanged. The empty word has no transition.

## Depends on

- [Label-indexed BPA equations](label-indexed-equations.md)

## Proof depends on

None.

## Sources

- H. DeYoung, A. Mordido, F. Pfenning and A. Das, [“Parametric Subtyping for Structural Parametric Polymorphism”](https://doi.org/10.1145/3632932), *Proc. ACM Program. Lang.* 8 (POPL), article 90 (2024), §2.3.1, labeled transition rule ([published text](https://www.cs.cmu.edu/~fp/papers/popl24.pdf)).
