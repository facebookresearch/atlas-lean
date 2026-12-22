# Weakening of target judgments for ML modules

In the $F_\omega$ calculus used for module elaboration, let $\Gamma'\supseteq\Gamma$ with $\Gamma'$ well formed. Here context inclusion is read as inclusion of the visible bindings: each type variable and term variable of $\Gamma$ has the same lookup in $\Gamma'$. In particular equality is allowed, but shadowing that changes a lookup is not an extension in this sense.

For every target type operator $A$, kind $\kappa$ and term $e$:

- $\Gamma\vdash A:\kappa$ implies $\Gamma'\vdash A:\kappa$.
- $\Gamma\vdash e:A$ implies $\Gamma'\vdash e:A$.

## Depends on

- [Target typing for ML module elaboration](ml-module-target-typing.md)

## Proof depends on

None.

## Sources

- A. Rossberg, C. Russo and D. Dreyer, [*F-ing modules*](https://people.mpi-sws.org/~dreyer/papers/f-ing/firstview-journal.pdf), *Journal of Functional Programming* (2014), FirstView, §3, p. 9, paragraph following Fig. 4 (rightmost lookup) and Lemma 3.4(1–2) (weakening). The reading of inclusion above is this page's convention.
