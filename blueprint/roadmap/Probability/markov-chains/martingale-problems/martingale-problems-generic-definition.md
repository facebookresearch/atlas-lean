# Martingale problems

Let $E$ be a metric space (for example a compact one such as $[0,1]$ or a simplex), let $A$ be a linear operator with domain $\mathcal D(A)$ in the bounded measurable functions on $E$ and values bounded measurable (typically $\mathcal D(A)\subseteq C(E)$ and $Af\in C(E)$), and let $\mu$ be a probability measure on $E$. A process $X=(X_t)_{t\ge0}$ on a probability space $(\Omega,\mathcal F,\mathbb P)$ with a filtration $(\mathcal F_t)$ **solves the $(A,\mu)$ martingale problem** with respect to $(\mathcal F_t)$ if

1. $X$ is $(\mathcal F_t)$-adapted, with paths in a stated class: continuous, or càdlàg;
2. $X_0$ has law $\mu$;
3. for every $f\in\mathcal D(A)$,

    $$M^f_t=f(X_t)-f(X_0)-\int_0^tAf(X_s)\,ds$$

    is an $(\mathcal F_t)$-martingale.

A solution with respect to some filtration is a solution with respect to the natural filtration of $X$. The **graph** of $A$ is $\{(f,Af):f\in\mathcal D(A)\}$; a martingale problem may equally be posed for a set of pairs $(f,g)$, with $g$ in place of $Af$. **Uniqueness** holds for $(A,\mu)$ if any two solutions, possibly on different probability spaces, have the same finite-dimensional distributions; the martingale problem is **well posed** in the stated path class if for every initial law $\mu$ a solution exists and uniqueness holds.

For $E=[0,1]$, continuous paths, test functions $C^2$ and $A=L_\sigma$ the Wright–Fisher backward generator with scaled selection coefficient $\sigma$, this is the [martingale problem for the Wright–Fisher diffusion](../../../Biology/population-genetics/diffusion-theory/fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md).

## Proof depends on

- [General optional stopping for uniformly integrable martingales](../../martingales/optional-stopping-theorem/integral-stopped-value-at-top-eq-of-unif.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Expansion

A full definition page must fix:

- **Measurability of the time integral.** Write $\mathcal F_t^X=\sigma(X_r:0\le r\le t)$. For each fixed $t>0$, partition $[0,t]$ by the grid $\{kt/2^n:0\le k\le 2^n\}$, and let $r_n(u)$ be the smallest grid point at or above $u$. These are finite-valued Borel maps, with $r_n(t)=t$ and $r_n(u)\downarrow u$. Each step approximation $(u,\omega)\mapsto X_{r_n(u)}(\omega)$ is $\mathcal B([0,t])\otimes\mathcal F_t^X$-measurable: it uses finitely many Borel time cells and evaluations measurable in $\mathcal F_t^X$. Right-continuity gives the pointwise limit $X_u(\omega)$, so this restriction is product-measurable, as in the linked definition of progressiveness. The case $t=0$ uses only $X_0$. Compose the limit with the bounded Borel function $Af$; one need not assume that $Af(X_{r_n(u)})$ converges, since $Af$ need not be continuous. Integration in $u$ gives an $\mathcal F_t^X$-measurable time integral, and $M_t^f$ is $\mathcal F_t^X$-measurable with $|M_t^f|\le 2\lVert f\rVert_\infty+t\lVert Af\rVert_\infty$.
- **Restriction to the natural filtration.** If $X$ is adapted to a given filtration $(\mathcal F_t)$, then $\mathcal F_s^X\subseteq\mathcal F_s$. For $s\le t$, the tower property gives $\mathbb E[M_t^f\mid\mathcal F_s^X]=\mathbb E[M_s^f\mid\mathcal F_s^X]=M_s^f$ when the martingale identity holds in the given filtration. Conversely, a solution in its natural filtration is a solution in some filtration by choosing that one. This equivalence does not assert preservation under arbitrary enlargement.
- The bridge to the Wright–Fisher instance: a process solves the Wright–Fisher martingale problem with parameter $\sigma$ exactly when it solves the generic problem for $A=L_\sigma$ on $C^2$ test functions (a $C^2$ function on $\mathbb R$ and its restriction to $[0,1]$ give the same compensated process).

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>, Ch. 4 (martingale problems).
- D. W. Stroock and S. R. S. Varadhan, *Multidimensional Diffusion Processes*, Grundlehren 233, Springer (1979), <https://books.google.com/books?id=vKC1BwAAQBAJ> (the martingale-problem formulation).
