# Weakly reversible networks with critical siphons are strictly catalytic

This page concerns weakly reversible chemical reaction networks that have a critical siphon. It asks whether such networks must be catalytic in the strict sense defined below.

**Setting.** A reaction network $G = (\mathscr{S},\mathscr{R})$ has a finite set $\mathscr{S}$ of species and a finite set $\mathscr{R}$ of reactions $y \to y'$ between complexes $y, y' \in \mathbb{R}^{\mathscr{S}}$. Its reaction graph has the complexes as vertices and the reactions as directed edges. $G$ is *chemical* if all complexes lie in $\mathbb{N}^{\mathscr{S}}$ (vectors of nonnegative integers), and *weakly reversible* if every reaction belongs to a directed cycle of its reaction graph. A *dilution* of $y \to y'$ by $w \ge 0$ is the reaction $y + w \to y' + w$, and a *reaction pathway* $y \Rightarrow_G y'$ is a finite sequence of dilutions of $G$-reactions. For $T \subseteq \mathscr{S}$:

- $T$ is a *siphon* if every reaction producing a species of $T$ consumes a species of $T$;
- $T$ is *critical* if no nonzero positive conservation law $w \cdot x$ ($w \ge 0$, $w \perp \operatorname{span}\{y'-y\}$) has support $\{i : w_i > 0\}$ in $T$;
- $T$ is *catalytic* if some pathway $y \Rightarrow_G y'$ has $\operatorname{supp}\min(y,y') = T$, where $\min$ is the componentwise minimum and $\operatorname{supp} z = \{i : z_i \neq 0\}$, while there is no pathway $y - \min(y,y') \Rightarrow_G y' - \min(y,y')$, and *strictly catalytic* if moreover there is no pathway $k(y - \min(y,y')) \Rightarrow_G k(y' - \min(y,y'))$ for every real $k > 0$.

The network $G$ is *catalytic* (resp. *strictly catalytic*) if some subset of $\mathscr{S}$ is.

**Theorem.** In the setting above, every weakly reversible chemical network with a critical siphon is strictly catalytic (hence catalytic).

## Depends on

- [Is Siphon](../../siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/is-siphon.md)
- [Weakly reversible reaction network](../../../../../../Dynamics/smooth-dynamics/polynomial-networks-and-deficiency/is-weakly-reversible.md)

## Proof depends on

- [Critical, drainable and self-replicable sets](critical-drainable-and-self-replicable-sets.md)
- [Self-replicable siphons are strictly catalytic](self-replicable-siphons-are-strictly-catalytic.md)

## Sources

- Abhishek Deshpande and Manoj Gopalkrishnan, "Autocatalysis in Reaction Networks", Bulletin of Mathematical Biology 76 (2014), 2570–2595, <https://doi.org/10.1007/s11538-014-0024-x>; numbering as in arXiv:1309.3957: Theorem 7.13.
