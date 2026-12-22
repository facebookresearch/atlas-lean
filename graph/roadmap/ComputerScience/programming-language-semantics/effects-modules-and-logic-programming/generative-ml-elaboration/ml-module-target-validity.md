# Validity of target judgments for ML modules

In the $F_\omega$ calculus used for module elaboration, let $\Gamma$ be any context, $A$ a target type and $e$ a target term. The following implications hold without a separate hypothesis that $\Gamma$ is well formed:

- If $\Gamma\vdash A:\Omega$, then $\Gamma$ is well formed.
- If $\Gamma\vdash e:A$, then $\Gamma\vdash A:\Omega$.

Here $\Omega$ is the kind of term types.

## Depends on

- [Target typing for ML module elaboration](ml-module-target-typing.md)

## Proof depends on

None.

## Sources

- A. Rossberg, C. Russo and D. Dreyer, [*F-ing modules*](https://people.mpi-sws.org/~dreyer/papers/f-ing/firstview-journal.pdf), *Journal of Functional Programming* (2014), FirstView, §3, Lemma 3.3(1–2), p. 9.
