# Networks without drainable siphons persist

This page gives a combinatorial condition on the siphons of a positive reaction network under which no species approaches extinction under mass-action kinetics, for all positive rate constants and all positive initial concentrations.

**Setting.** A reaction network $G = (\mathscr{S},\mathscr{R})$ has a finite set $\mathscr{S}$ of species and a finite set $\mathscr{R}$ of reactions $y \to y'$ between complexes $y, y' \in \mathbb{R}^{\mathscr{S}}$. $G$ is *positive* if all complexes lie in $\mathbb{R}^{\mathscr{S}}_{\ge 0}$. A *dilution* of $y \to y'$ by $w \ge 0$ is the reaction $y + w \to y' + w$, and a *reaction pathway* $y \Rightarrow_G y'$ is a finite sequence of dilutions of $G$-reactions. For $T \subseteq \mathscr{S}$:

- $T$ is a *siphon* if every reaction producing a species of $T$ consumes a species of $T$;
- $T$ is *drainable* if some pathway $y \Rightarrow_G y'$ has $(y'-y)_i < 0$ for all $i \in T$.

$G$ is *persistent* if for all positive rate constants $k_{y\to y'} > 0$ and positive initial data $x(0) \in \mathbb{R}^{\mathscr{S}}_{>0}$, no omega-limit point (a limit of $x(t_n)$ along times $t_n \to \infty$) of the mass-action ODE $\dot x = \sum_{y \to y' \in \mathscr{R}} k_{y\to y'}(y'-y)x^y$, where $x^y = \prod_{i \in \mathscr{S}} x_i^{y_i}$, lies on the boundary of the orthant, that is, the set of points of $\mathbb{R}^{\mathscr{S}}_{\ge 0}$ with some coordinate zero.

**Theorem.** Let $G$ be a positive reaction network. If $G$ has no drainable siphons, then $G$ is persistent.

## Depends on

- [Is Siphon](../../siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/is-siphon.md)

## Proof depends on

None.

## Expansion

Since omega-limit points on the boundary vanish on a siphon and solutions there can only approach siphons that can be drained, excluding drainable siphons yields persistence, refining the classical criterion that networks without critical siphons are persistent.

## Sources

- Abhishek Deshpande and Manoj Gopalkrishnan, "Autocatalysis in Reaction Networks", Bulletin of Mathematical Biology 76 (2014), 2570–2595, <https://doi.org/10.1007/s11538-014-0024-x>; numbering as in arXiv:1309.3957: Theorem 5.3.
