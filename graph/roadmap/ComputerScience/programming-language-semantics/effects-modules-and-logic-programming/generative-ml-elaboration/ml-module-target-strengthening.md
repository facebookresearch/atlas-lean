# Strengthening of target kinding for ML modules

Let $\Gamma$ and $\Gamma'$ be contexts of the target $F_\omega$ calculus, with $\Gamma'$ well formed and $\Gamma'\subseteq\Gamma$. As in [Weakening of target judgments for ML modules](ml-module-target-weakening.md), inclusion means that each variable visible in $\Gamma'$ has the same lookup in $\Gamma$. Put $D=\mathrm{dom}(\Gamma)\setminus\mathrm{dom}(\Gamma')$.

For every type operator $A$ and kind $\kappa$, if $\Gamma\vdash A:\kappa$ and no free variable of $A$ belongs to $D$, then $\Gamma'\vdash A:\kappa$. When $D$ is empty the condition on free variables is automatic.

## Depends on

- [Target typing for ML module elaboration](ml-module-target-typing.md)

## Proof depends on

None.

## Sources

- A. Rossberg, C. Russo and D. Dreyer, [*F-ing modules*](https://people.mpi-sws.org/~dreyer/papers/f-ing/firstview-journal.pdf), *Journal of Functional Programming* (2014), FirstView, §3, p. 9, Lemma 3.5(1) (strengthening for kinding). The reading of inclusion above is this page's convention, as on the weakening page.
