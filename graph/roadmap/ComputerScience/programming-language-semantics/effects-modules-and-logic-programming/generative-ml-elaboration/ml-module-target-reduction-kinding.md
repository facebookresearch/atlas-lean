# Kinding is preserved by βη-reduction for ML modules

In the $F_\omega$ calculus used for module elaboration, one-step $\beta\eta$-reduction $A\to A'$ on raw type operators is the closure under every type former, including under the binders of $\lambda$, $\forall$ and $\exists$ and inside each field of a record type, of the two contractions

$$
(\lambda\alpha:\kappa.\,A_1)\,A_2\;\to\;A_1[A_2/\alpha]
\qquad\text{and}\qquad
\lambda\alpha:\kappa.\,(A\,\alpha)\;\to\;A\quad\text{if }\alpha\notin\mathrm{fv}(A),
$$

where substitution avoids capture. Write $A\to^{*}A'$ for a finite sequence of such steps, possibly empty.

For every context $\Gamma$, type operators $A,A'$ and kind $\kappa$,

$$
\Gamma\vdash A:\kappa\ \text{ and }\ A\to^{*}A'\quad\Longrightarrow\quad\Gamma\vdash A':\kappa.
$$

In particular, a $\beta\eta$ normal form reached from a type operator of kind $\kappa$ by reduction again has kind $\kappa$ in the same context. For the empty sequence the statement is trivial.

## Depends on

- [Target typing for ML module elaboration](ml-module-target-typing.md)

## Proof depends on

- [Kinding under parallel type substitution for ML modules](ml-module-target-type-substitution.md)
- [Strengthening of target kinding for ML modules](ml-module-target-strengthening.md)

## Expansion

The statement is derived here; the cited paper assumes it among the standard properties of its target calculus without stating it. An expansion should give the proof from a settled source, or link a Lean proof: induction on the reduction step, with the $\beta$ case by the substitution lemma and the $\eta$ case by strengthening.

## Sources

- A. Rossberg, C. Russo and D. Dreyer, [*F-ing modules*](https://people.mpi-sws.org/~dreyer/papers/f-ing/firstview-journal.pdf), *Journal of Functional Programming* (2014), FirstView, §3, pp. 9–11, Figs. 4–5 (target syntax, kinding and the $\beta$ and $\eta$ rules of type equivalence) and the paragraph following Theorem 3.7 ($\beta\eta$-reduction to normal forms). These supply the definitions only; the main result is derived here.
