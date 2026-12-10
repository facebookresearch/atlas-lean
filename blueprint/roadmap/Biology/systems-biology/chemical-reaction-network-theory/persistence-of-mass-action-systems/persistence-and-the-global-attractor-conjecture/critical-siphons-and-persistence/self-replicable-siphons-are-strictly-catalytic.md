# Self-replicable siphons are strictly catalytic

This page asks whether a self-replicable siphon of a positive reaction network acts as a catalyst in a strict sense: whether a pathway that makes all its species grow can still run, at some scale, once the part that its start and its end share is removed.

**Setting.** A reaction network $G = (\mathscr{S},\mathscr{R})$ has a finite set $\mathscr{S}$ of species and a finite set $\mathscr{R}$ of reactions $y \to y'$ between complexes $y, y' \in \mathbb{R}^{\mathscr{S}}$. $G$ is *positive* if all complexes lie in $\mathbb{R}^{\mathscr{S}}_{\ge 0}$. A *dilution* of $y \to y'$ by $w \ge 0$ is the reaction $y + w \to y' + w$, and a *reaction pathway* $y \Rightarrow_G y'$ is a finite sequence of dilutions of $G$-reactions. For complexes $y, y'$, $\min(y,y')$ is their componentwise minimum, that is, the vector with $i$-th component $\min(y_i, y'_i)$. For $T \subseteq \mathscr{S}$:

- $T$ is a *siphon* if every reaction producing a species of $T$ consumes a species of $T$;
- $T$ is *self-replicable* (autocatalytic) if some pathway $y \Rightarrow_G y'$ has $(y'-y)_i > 0$ for all $i \in T$.

A pathway $y \Rightarrow_G y'$ is *strictly catalytic* if for every real $k > 0$ there is no pathway $k(y - \min(y,y')) \Rightarrow_G k(y' - \min(y,y'))$. On this page, $T$ is a *strictly catalytic set* if some strictly catalytic pathway $y \Rightarrow_G y'$ has $(y'-y)_i > 0$ for all $i \in T$.

**Theorem.** Let $G$ be a positive reaction network and let $T \subseteq \mathscr{S}$ be a nonempty siphon. A self-replicable siphon is a strictly catalytic set: if $T$ is self-replicable, then every pathway $y \Rightarrow_G y'$ with $(y'-y)_i > 0$ for all $i \in T$ is strictly catalytic, so $T$ is a strictly catalytic set.

## Depends on

- [Is Siphon](../../siphons-and-binomial-primary-decomposition/siphon-prime-decomposition/is-siphon.md)

## Proof depends on

None.

## Sources

- Abhishek Deshpande and Manoj Gopalkrishnan, "Autocatalysis in Reaction Networks", Bulletin of Mathematical Biology 76 (2014), 2570–2595, <https://doi.org/10.1007/s11538-014-0024-x>; numbering as in arXiv:1309.3957: Corollary 7.11, with the proof of Theorem 7.10.
