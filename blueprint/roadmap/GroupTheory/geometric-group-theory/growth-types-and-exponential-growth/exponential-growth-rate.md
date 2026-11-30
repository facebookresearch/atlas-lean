# A finitely generated group has exponential growth type exactly when its growth rate exceeds one

Let $G$ be a finitely generated group with finite generating set $S$, growth function $\beta_{G,S}$ and growth rate $\varrho_{G,S}=\limsup_{n\to\infty}\beta_{G,S}(n)^{1/n}$. Then $\varrho_{G,S}>1$ if and only if $\beta_{G,S}$ is quasi-equivalent to $r\mapsto e^r$.

Since $\beta_{G,S}$ is submultiplicative, Fekete's lemma (Mathlib's [`Submultiplicative.tendsto_lim`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Subadditive.lean#L89 "Submultiplicative.tendsto_lim")) shows that $\beta_{G,S}(n)^{1/n}$ converges to $\inf_{n\ge1}\beta_{G,S}(n)^{1/n}$, so the $\limsup$ is a limit.

## Depends on

- [Growth rate of a finite generating family](../branch-and-thompson-groups/just-infinite-groups/growth-rate.md)
- [Growth function of a generating family](../growth-of-groups/growth.md)
- [Finitely generated group](../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)
- [Quasi-domination and quasi-equivalence of growth functions](quasi-domination-of-growth-functions.md)

## Proof depends on

- [The growth of a group is bounded by that of the free group on its generators](growth-is-bounded-by-the-free-group.md)

## Sources

- Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester 2022 (version of July 29, 2022), [author-hosted notes](https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf), Proposition 5.4.1.
