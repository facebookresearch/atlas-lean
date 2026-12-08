# Unambiguous utilities give a unique value

Let $X$ and $Z$ be complete separable metric spaces, $G : X \rightrightarrows Z$ a feasibility correspondence with graph $\Omega$, and $\underline f \le \bar f$ real functions on $X$. Let $V$ be the set of Borel measurable $v : X \to \mathbb{R}$ with $\underline f \le v \le \bar f$, ordered pointwise. A *policy* is a
Borel measurable $g : X \to Z$ with $g(x) \in G(x)$. Let $W : \Omega \times V \to \mathbb{R}$ be an aggregator, and assume (the source's Assumptions 1–4):

- (*semicontinuous bounds*) $\underline f$ and $\bar f$ are upper semicontinuous;
- (*invariance*) $\underline f(x) \le W(x, z, v) \le \bar f(x)$ for all $(x, z) \in \Omega$ and $v \in V$;
- (*basic properties*) $G$ is upper hemicontinuous with nonempty compact values, and for each $v \in V$ the map $(x, z) \mapsto W(x, z, v)$ is measurable on $\Omega$, and upper semicontinuous on $\Omega$ when $v$ is upper semicontinuous;
- (*monotonicity*) $v \ge v'$ implies $W(x, z, v) \ge W(x, z, v')$;
- (*monotone convergence*) if $v_n \in V$ converges monotonically to $v \in V$, then $W(x, z, v_n) \to W(x, z, v)$ for every $(x, z) \in \Omega$.

The Bellman operator is $(Tv)(x) = \sup_{z \in G(x)}W(x, z, v)$, a *value* is a $v \in V$ with $v = Tv$, and the Koopmans operator of a policy $g$ is $(T_gv)(x) = W(x, g(x), v)$.

1. *Multiplicity can occur* (Example 1). Take $X = [0, 1]$, $Z = \mathbb{R}_+$, $G(x) = [0, x]$, $\delta \in (0, 1)$ and $W(x, z, v) = \min\{x,\ \delta z + v(x - z)\}$. Both $v(x) = \delta x$ and $v(x) = x$ are fixed points of $T$.
2. *Uniqueness under unambiguous utilities* (Proposition 2). If, in addition, every policy $g$ has exactly one fixed point $v_g \in V$ of $T_g$ (the source's Assumption 5), then there is exactly one value $v \in V$.

In the source, $W$ is the planner's utility aggregator, for example $W(x, z, v) = (1 - \delta)u(x, z) + \delta\int v\,d\pi(x, z)$ for a Markov transition $\pi$, which covers many recursive preferences. The source extends $W$ to nonmeasurable arguments for the Bellman operator. Proposition 1 (existence of a least and a greatest value), the uniform-convergence result (Proposition 3), the principle-of-optimality characterizations of the extreme values (Propositions 4–5), the spectral-radius conditions (Proposition 6) and the applications are not stated here.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. Bloise, C. Le Van and Y. Vailakis, "Do not blame Bellman: it is Koopmans' fault", *Econometrica* 92(1):111–140, 2024, <https://doi.org/10.3982/ecta20386>, Section 3, Assumptions 1–5, Proposition 2 and Example 1 (pp.114–116).
