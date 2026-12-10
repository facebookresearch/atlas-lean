# Critical, drainable and self-replicable sets

This page relates three properties of a nonempty set of species in a positive reaction network: being critical, drainable, or self-replicable. It asks which of these properties imply the others, in particular for minimal critical siphons and for consistent networks.

**Setting.** A reaction network $G = (\mathscr{S},\mathscr{R})$ has a finite set $\mathscr{S}$ of species and a finite set $\mathscr{R}$ of reactions $y \to y'$ between complexes $y, y' \in \mathbb{R}^{\mathscr{S}}$. The vectors $y'-y$ are its reaction vectors. $G$ is *positive* if all complexes lie in $\mathbb{R}^{\mathscr{S}}_{\ge 0}$, and *consistent* if some strictly positive combination of reaction vectors vanishes. A *dilution* of $y \to y'$ by $w \ge 0$ is the reaction $y + w \to y' + w$, and a *reaction pathway* $y \Rightarrow_G y'$ is a finite sequence of dilutions of $G$-reactions. For $T \subseteq \mathscr{S}$:

- $T$ is a *siphon* if every reaction producing a species of $T$ consumes a species of $T$;
- $T$ is *critical* if no nonzero positive conservation law $w \cdot x$ ($w \ge 0$, $w \perp \operatorname{span}\{y'-y\}$) has support $\{i : w_i > 0\}$ in $T$;
- $T$ is *self-replicable* (autocatalytic) if some pathway $y \Rightarrow_G y'$ has $(y'-y)_i > 0$ for all $i \in T$, and *drainable* if some pathway has $(y'-y)_i < 0$ for all $i \in T$;
- $T$ is a *minimal critical siphon* if it is a nonempty critical siphon that properly contains no other nonempty critical siphon.

**Theorem.** Let $G$ be a positive reaction network and $\emptyset \neq T \subseteq \mathscr{S}$. (1) If $T$ is drainable or self-replicable, then $T$ is critical. (2) If $T$ is a minimal critical siphon, then $T$ is drainable or self-replicable. (3) If $G$ is consistent, then $T$ is critical $\iff$ drainable $\iff$ self-replicable.

## Depends on

- [Is Siphon](../../siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/is-siphon.md)

## Proof depends on

None.

## Expansion

A positive conservation law supported in $T$ would be constant along every pathway, which is impossible if the pathway strictly increases (or strictly decreases) all species of $T$; this gives (1). For (2), the restricted stoichiometric matrix of a minimal critical siphon has a sign structure (a "strongly diffusive" matrix after suitable reduction), and a convex rank–nullity alternative for such matrices shows that either a nonnegative kernel vector exists (contradicting criticality) or the cone of rows contains a strictly positive or strictly negative vector, i.e. a self-replicating or draining pathway.

## Sources

- Abhishek Deshpande and Manoj Gopalkrishnan, "Autocatalysis in Reaction Networks", Bulletin of Mathematical Biology 76 (2014), 2570–2595, <https://doi.org/10.1007/s11538-014-0024-x>; numbering as in arXiv:1309.3957: Theorem 4.9.
