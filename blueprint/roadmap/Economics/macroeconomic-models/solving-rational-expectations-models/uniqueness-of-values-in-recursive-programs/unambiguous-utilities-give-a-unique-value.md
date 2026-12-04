# Unambiguous utilities give a unique value

Let $X$ and $Z$ be complete separable metric spaces, $G : X \rightrightarrows Z$ a feasibility correspondence with graph $\Omega$, and $\underline f \le \bar f$ real functions on $X$. Let $V$ be the set of Borel measurable $v : X \to \mathbb{R}$ with $\underline f \le v \le \bar f$, ordered pointwise. A *policy* is a
Borel measurable $g : X \to Z$ with $g(x) \in G(x)$. Let $W : \Omega \times V \to \mathbb{R}$ be an aggregator such that:

- (*invariance*) $\underline f(x) \le W(x, z, v) \le \bar f(x)$ for all $(x, z) \in \Omega$ and $v \in V$;
- (*measurability*) $(x, z) \mapsto W(x, z, v)$ is measurable on $\Omega$ for each $v \in V$;
- (*monotonicity*) $v \ge v'$ implies $W(x, z, v) \ge W(x, z, v')$;
- (*monotone convergence*) if $v_n \in V$ converges monotonically to $v \in V$, then $W(x, z, v_n) \to W(x, z, v)$ for every $(x, z) \in \Omega$.

The Bellman operator is $(Tv)(x) = \sup_{z \in G(x)}W(x, z, v)$, a *value* is a $v \in V$ with $v = Tv$, and the Koopmans operator of a policy $g$ is $(T_gv)(x) = W(x, g(x), v)$.

1. *Multiplicity can occur* (Example 1). Take $X = [0, 1]$, $Z = \mathbb{R}_+$, $G(x) = [0, x]$, $\delta \in (0, 1)$ and $W(x, z, v) = \min\{x,\ \delta z + v(x - z)\}$. Both $v(x) = \delta x$ and $v(x) = x$ are fixed points of $T$.
2. *Uniqueness under unambiguous utilities* (Proposition 2).
    - *Hypotheses.* Suppose that every policy $g$ has exactly one fixed point $v_g \in V$ of $T_g$ (the source's Assumption 5). Suppose also that there are a least value $\underline v$ and a greatest value $\bar v$ in $V$, and a policy $g^*$ with $\bar v = T_{g^*}\bar v$.
    - *Conclusion.* Then $\underline v = \bar v$, so the value is unique.

*Proof.*

*Part 1.* For $v(x) = \delta x$, $\delta z + v(x - z) = \delta x$ for every $z$, so $(Tv)(x) = \min\{x, \delta x\} = \delta x$. For $v(x) = x$, $\delta z + v(x - z) = x - (1 - \delta)z \le x$, with equality at $z = 0$, so $(Tv)(x) = x$.

*Part 2.*

- *$T_g$ maps $V$ to $V$.* By measurability, composing with the measurable $x \mapsto (x, g^*(x))$ gives a measurable function, and invariance keeps it within the bounds.
- *Decreasing iteration.* Put $w_0 = \underline v$ and $w_{n+1} = T_{g^*}w_n$. Then $w_1 = T_{g^*}\underline v \le T\underline v = \underline v = w_0$, and monotonicity gives $w_{n+1} \le w_n$ by induction. The sequence is bounded below by $\underline f$, so it converges pointwise and monotonically to a measurable $w \in V$.
- *The limit is a fixed point.* By monotone convergence, $(T_{g^*}w)(x) = \lim_nW(x, g^*(x), w_n) = \lim_nw_{n+1}(x) = w(x)$.
- *Conclusion.* By uniqueness for $T_{g^*}$, $w = v_{g^*} = \bar v$. Since $w \le w_0 = \underline v \le \bar v$, it follows that $\underline v = \bar v$. $\square$

A numerical check of Example 1 on a grid, over $200$ values of $\delta$, confirms both fixed points to machine precision.

In the source, $W$ is the planner's utility aggregator, for example $W(x, z, v) = (1 - \delta)u(x, z) + \delta\int v\,d\pi(x, z)$ for a Markov transition $\pi$, which covers many recursive preferences. The source's Assumptions 1–4, which also include semicontinuity of the bounds and of $W$ and
compactness and upper hemicontinuity of $G$, give the existence of the least and greatest values (Proposition 1, with $\bar v$ upper semicontinuous), and the source obtains an optimal policy for $\bar v$ from these properties.
This page takes those values and that optimal policy as explicit hypotheses instead. The source extends $W$ to nonmeasurable arguments for the Bellman operator; the argument here only evaluates $W$ on $V$. Proposition 1,
the uniform-convergence result (Proposition 3), the principle-of-optimality characterizations of the extreme values (Propositions 4–5), the spectral-radius conditions (Proposition 6) and the applications are not stated
here. The proofs are this page's own.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. Bloise, C. Le Van and Y. Vailakis, "Do not blame Bellman: it is Koopmans' fault", *Econometrica* 92(1):111–140, 2024, <https://doi.org/10.3982/ecta20386>, Section 3, Assumptions 1–5, Proposition 2 and Example 1 (pp.114–116).
