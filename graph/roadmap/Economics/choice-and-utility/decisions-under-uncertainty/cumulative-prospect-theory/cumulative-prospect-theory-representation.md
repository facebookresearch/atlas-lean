# Cumulative prospect theory representation theorem

On monetary acts over finitely many states, weak order, strong monotonicity, continuity and sign-comonotonic tradeoff consistency are equivalent to cumulative prospect theory with a ratio-scale value function and separate capacities for gains and losses.

**Setting.** Fix an integer $n \ge 3$ and the state space $S = \{1, \dots, n\}$. An act is a vector $f \in \mathbb{R}^S$, where $f(s)$ is the monetary outcome in state $s$ relative to the reference point $0$; outcomes $f(s) > 0$ are gains and $f(s) < 0$ losses. For an act $f$, a state $i$ and $\alpha \in \mathbb{R}$, $\alpha_i f$ is the act equal to $\alpha$ at $i$ and to $f$ elsewhere. A capacity on $2^S$, as defined for capacities, is *strictly monotone* if $W(A) < W(B)$ whenever $A \subsetneq B$. For a permutation $\rho$ of $S$ and $k \in \{0, 1, \dots, n\}$, the *sign-comonotonic set* $C_{\rho,k}$ consists of the acts $f$ with $f(\rho(1)) \ge f(\rho(2)) \ge \dots \ge f(\rho(n))$, $f(\rho(j)) \ge 0$ for $j \le k$, and $f(\rho(j)) \le 0$ for $j > k$.

Given a strictly increasing continuous $v\colon \mathbb{R} \to \mathbb{R}$ with $v(0) = 0$ and capacities $W^{+}, W^{-}$ on $2^S$, the *cumulative prospect theory value* of an act $f$ is

$$\mathrm{CPT}(f) = \int_0^{\infty} W^{+}(\{s : v(f(s)) > t\})\,dt - \int_{-\infty}^{0} W^{-}(\{s : v(f(s)) < t\})\,dt.$$

The axioms on a relation $\succsim$ on $\mathbb{R}^S$ are:

- *weak order*: $\succsim$ is complete and transitive;
- *strong monotonicity*: if $f(s) \ge g(s)$ for every $s$ and $f \ne g$, then $f \succ g$;
- *continuity*: for every $f$ the sets $\{g : g \succsim f\}$ and $\{g : f \succsim g\}$ are closed in $\mathbb{R}^S$;
- *sign-comonotonic tradeoff consistency*: for all states $i, j$, all $\alpha, \beta, \gamma, \delta \in \mathbb{R}$ and all acts $f, g, f', g'$, if $\alpha_i f \precsim \beta_i g$, $\gamma_i f \succsim \delta_i g$ and $\alpha_j f' \succsim \beta_j g'$, then $\gamma_j f' \succsim \delta_j g'$, provided that the four acts $\alpha_i f, \beta_i g, \gamma_i f, \delta_i g$ lie in one sign-comonotonic set and the four acts $\alpha_j f', \beta_j g', \gamma_j f', \delta_j g'$ lie in one sign-comonotonic set.

**Theorem (Wakker–Tversky 1993).** For a relation $\succsim$ on $\mathbb{R}^S$ the following are equivalent:

1. $\succsim$ satisfies weak order, strong monotonicity, continuity and sign-comonotonic tradeoff consistency;
2. there exist a continuous strictly increasing $v\colon \mathbb{R} \to \mathbb{R}$ with $v(0) = 0$ and strictly monotone capacities $W^{+}, W^{-}$ on $2^S$ such that $f \succsim g \iff \mathrm{CPT}(f) \ge \mathrm{CPT}(g)$ for all $f, g \in \mathbb{R}^S$.

In that case $W^{+}$ and $W^{-}$ are unique and $v$ is unique up to multiplication by a positive constant.

## Depends on

- [Capacities and the Choquet integral](../choquet-expected-utility/choquet-capacity-and-integral.md)
- [Rational preference relation](../../preference-relations-and-choice/preference.md)

## Proof depends on

- [Additive representation on rank-ordered sets](../../ordinal-utility-representation/wakker-additive-representation-rank-ordered-sets.md)
- [Utility representation of a preference](../../ordinal-utility-representation/represents.md)

## Expansion

- Necessity: on each sign-comonotonic set the CPT value is a weighted sum $\sum_s \pi_s v(f(s))$ with fixed decision weights $\pi_s > 0$, from which strong monotonicity, continuity and tradeoff consistency follow by direct computation.
- Additive conjoint measurement on comonotonic cones: each sign-comonotonic set $C_{\rho,k}$ is a closed convex cone in $\mathbb{R}^S$ on which the outcomes can be varied state by state within the rank and sign constraints. Setting $f = g = h$, $\beta = \alpha$, $\delta = \gamma$ and $i = j$ in sign-comonotonic tradeoff consistency uses reflexivity on the first two premises to yield single-coordinate independence on $C_{\rho,k}$: $\alpha_i f' \succsim \alpha_i g' \implies \gamma_i f' \succsim \gamma_i g'$ whenever all four acts lie in $C_{\rho,k}$. Subset coordinate independence for any $A \subseteq S$ then follows by changing the common coordinates off $A$ one at a time, first up to the coordinatewise maximum $p \vee q$ (highest rank first) and then down to $q$ (lowest rank first), since coordinatewise maxima preserve both rank order and sign so every intermediate act stays in $C_{\rho,k}$ (cf. Wakker 1989 *JME*, Section 4, Lemma 4.1). Applying [Additive representation on rank-ordered sets](../../ordinal-utility-representation/wakker-additive-representation-rank-ordered-sets.md) on $C_{\rho,k}$ gives a continuous, strictly increasing additive representation $\sum_s V_s(f(s))$ on $C_{\rho,k}$, unique up to a common positive affine transformation.
- Sufficiency across sets: use tradeoff consistency across sign-comonotonic sets to make every $V_s$ a positive multiple $\pi_s v$ of one function $v$ with $v(0) = 0$.
- Glue the sets: show that the decision weights on overlapping sign-comonotonic sets come from capacities $W^{+}$ on gain ranks and $W^{-}$ on loss ranks, and derive uniqueness.

## Remarks

The source's claims beyond the statement above. Tversky and Kahneman (1992, p. 299) write that their "Section 1.1 introduces the (two-part) cumulative functional" and that "An axiomatic analysis of cumulative prospect theory is presented in the appendix." Wakker and Tversky (1993, Section 8.1, p. 160) write, after Observation 8.1: "Thus in Theorem 2.c of Tversky and Kahneman (1992), the condition of double matching can be omitted."

## Sources

- Peter Wakker and Amos Tversky, "An axiomatization of cumulative prospect theory", *Journal of Risk and Uncertainty* 7(2):147–175, 1993, [doi:10.1007/bf01065812](https://doi.org/10.1007/bf01065812), Theorem 6.3 (p. 159) with Observation 8.1 (p. 160), which drops gain-loss consistency when $n \ge 3$ and strong monotonicity holds.
- Amos Tversky and Daniel Kahneman, "Advances in prospect theory: Cumulative representation of uncertainty", *Journal of Risk and Uncertainty* 5(4):297–323, 1992, [doi:10.1007/bf00122574](https://doi.org/10.1007/bf00122574), Section 1.1 (the cumulative functional) and the Appendix (axiomatic analysis).
- Gerard Debreu, "Topological methods in cardinal utility theory", in *Mathematical Methods in the Social Sciences* (1960), reprinted in *Mathematical Economics: Twenty Papers of Gerard Debreu*, Cambridge University Press, pp. 120–132, [doi:10.1017/ccol052123736x.010](https://doi.org/10.1017/ccol052123736x.010), Theorem 3 (additive representation with at least three essential components).
- Peter P. Wakker, *Additive Representations of Preferences*, Theory and Decision Library, Springer, 1989, [doi:10.1007/978-94-015-7815-8](https://doi.org/10.1007/978-94-015-7815-8), Theorem III.6.6 (additive representation on rank-ordered sets, as used in Wakker and Tversky 1993, Appendix A2).
