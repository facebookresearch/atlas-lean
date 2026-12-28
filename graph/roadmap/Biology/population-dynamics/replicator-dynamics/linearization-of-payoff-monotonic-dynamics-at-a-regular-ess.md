# Linearization of a payoff-monotonic dynamics at a regular evolutionarily stable strategy

Let $A$ be a real $n \times n$ payoff matrix, let $\dot x_i = x_i g_i(x)$ be a [payoff-monotonic dynamics](payoff-monotonic-dynamics.md) for $A$ with vector field $X(x) = (x_i g_i(x))_i$, and let $R$ be the [replicator field](../stability-of-boundary-evolutionarily-stable-stra/replicator-field.md) of $A$. Let $p$ be a [regular evolutionarily stable strategy](../stability-of-boundary-evolutionarily-stable-stra/is-regular-ess.md) of $A$ with support $S = \{i : p_i > 0\}$. Write $H_0 = \{z \in \mathbb R^n : \sum_i z_i = 0\}$ and $T_S = \{z \in H_0 : z_i = 0 \text{ for } i \notin S\}$; the derivatives $DX(p)$ and $DR(p)$ are taken along $H_0$.

1. $g_i(p) = 0$ for $i \in S$ and $g_i(p) < 0$ for $i \notin S$. In particular $X(p) = 0$.
2. $DX(p)$ maps $H_0$ into $H_0$ and $T_S$ into $T_S$, and there is a real number $c \ge 0$ with

    $$
    DX(p) z = c\, DR(p) z \qquad (z \in T_S).
    $$

    If $S$ has at least two elements, then $c$ is unique, and $c > 0$ if and only if for some $i, j \in S$ the linear functional $z \mapsto D(g_i - g_j)(p) z$ is not identically zero on $T_S$.
3. For $z \in H_0$ and $i \notin S$, $(DX(p) z)_i = g_i(p) z_i$. Hence the complex eigenvalues of $DX(p)$ on $H_0$, with multiplicity, are the numbers $c \mu$ for the eigenvalues $\mu$ of $DR(p)$ on $T_S$, together with the numbers $g_i(p)$ for $i \notin S$.

The factor $c$ concerns the directions of the face of $p$ only: for $i \notin S$ the transversal eigenvalue $g_i(p)$ need not be $c$ times the corresponding eigenvalue $(Ap)_i - p \cdot Ap$ of the replicator field.

## Depends on

- [Payoff-monotonic dynamics of a matrix game](payoff-monotonic-dynamics.md)
- [Is Regular ESS](../stability-of-boundary-evolutionarily-stable-stra/is-regular-ess.md)
- [Replicator Field](../stability-of-boundary-evolutionarily-stable-stra/replicator-field.md)
- [Replicator Jacobian](../stability-of-boundary-evolutionarily-stable-stra/replicator-jacobian.md)

## Proof depends on

- [An evolutionarily stable state is a Nash equilibrium](../stability-of-evolutionarily-stable-states/is-nash-2.md)

## Expansion

A good expansion first finds the locator of the regularity hypothesis and of the linearization in Cressman's paper and compares the statement with them, then gives pages for:

- the values of the growth rates at a regular evolutionarily stable strategy (item 1);
- two linear functionals of which one vanishes, and is positive, only where the other does: they are proportional with a nonnegative factor;
- the linear independence on $T_S$ of the payoff differences $z \mapsto (Az)_i - (Az)_{i_0}$, $i \in S \setminus \{i_0\}$, for a regular evolutionarily stable strategy, which makes the factor the same for all pairs of strategies;
- the block form of the derivative and its eigenvalues (item 3).

## Sources

- R. Cressman, *Local stability of smooth selection dynamics for normal form games*, Math. Social Sci. 34 (1997), 1–19 (not read; unverified), for smooth selection dynamics near a regular evolutionarily stable strategy.
- J. Hofbauer and K. Sigmund, *Evolutionary game dynamics*, Bull. Amer. Math. Soc. (N.S.) 40 (2003), 479–519, Sec. 3.2 (not read; unverified), <https://doi.org/10.1090/S0273-0979-03-00988-1>, for payoff-monotonic dynamics.

The main result is derived here.
