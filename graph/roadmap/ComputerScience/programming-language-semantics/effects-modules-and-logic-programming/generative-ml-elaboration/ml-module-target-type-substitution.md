# Kinding under parallel type substitution for ML modules

Let $\Gamma$ and $\Gamma'$ be contexts of the target $F_\omega$ calculus. Write $\sigma=[\bar U/\bar\alpha]$ for simultaneous substitution of a list of type operators for a list of type variables of the same length. The empty lists give the identity substitution. The judgment $\Gamma'\vdash\sigma:\Gamma$ means that all four conditions hold:

1. $\Gamma'$ is well formed.
2. Every variable in $\bar\alpha$ belongs to the domain of $\Gamma$.
3. For each type variable $\beta$ in that domain, $\Gamma'\vdash\beta\sigma:\Gamma(\beta)$, including when $\sigma$ leaves $\beta$ unchanged.
4. For each term variable $x$ in that domain, $\Gamma'\vdash x:\Gamma(x)\sigma$.

If $\Gamma'\vdash\sigma:\Gamma$, then for every type operator $A$ and kind $\kappa$,

$$
\Gamma\vdash A:\kappa \quad\Longrightarrow\quad \Gamma'\vdash A\sigma:\kappa.
$$

## Depends on

- [Target typing for ML module elaboration](ml-module-target-typing.md)

## Proof depends on

None.

## Sources

- A. Rossberg, C. Russo and D. Dreyer, [*F-ing modules*](https://people.mpi-sws.org/~dreyer/papers/f-ing/firstview-journal.pdf), *Journal of Functional Programming* (2014), FirstView: §3, p. 11, Definition 3.8 (typed parallel substitutions) and Lemma 3.9(1) (kinding).
