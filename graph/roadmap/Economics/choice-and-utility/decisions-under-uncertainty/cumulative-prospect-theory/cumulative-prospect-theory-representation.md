# Cumulative prospect theory representation theorem

On monetary acts over a finite set of at least three states, weak order, strong monotonicity, continuity and sign-comonotonic tradeoff consistency are equivalent to cumulative prospect theory with a ratio-scale value function and separate capacities for gains and losses.

**Setting.** Fix an integer $n \ge 3$ and the state space $S = \{1, \dots, n\}$. An act is a vector $f \in \mathbb{R}^S$, where $f(s)$ is the monetary outcome in state $s$ relative to the reference point $0$; outcomes $f(s) > 0$ are gains and $f(s) < 0$ losses. For an act $f$, a state $i$ and $\alpha \in \mathbb{R}$, $\alpha_i f$ is the act equal to $\alpha$ at $i$ and to $f$ elsewhere. A capacity on $2^S$, as defined for capacities, is *strictly monotone* if $W(A) < W(B)$ whenever $A \subsetneq B$. For a permutation $\rho$ of $S$ and $k \in \{0, 1, \dots, n\}$, the *sign-comonotonic set* $C_{\rho,k}$ consists of the acts $f$ with $f(\rho(1)) \ge f(\rho(2)) \ge \dots \ge f(\rho(n))$, $f(\rho(j)) \ge 0$ for $j \le k$, and $f(\rho(j)) \le 0$ for $j > k$.

Given a strictly increasing continuous $v\colon \mathbb{R} \to \mathbb{R}$ with $v(0) = 0$ and capacities $W^{+}, W^{-}$ on $2^S$, the *cumulative prospect theory value* of an act $f$ is

$$\mathrm{CPT}(f) = \int_0^{\infty} W^{+}(\{s : v(f(s)) > t\})\,dt - \int_{-\infty}^{0} W^{-}(\{s : v(f(s)) < t\})\,dt.$$

The axioms on a relation $\succsim$ on $\mathbb{R}^S$ are:

- *weak order*: $\succsim$ is complete and transitive;
- *strong monotonicity*: if $f(s) \ge g(s)$ for every $s$ and $f \ne g$, then $f \succ g$;
- *continuity*: for every $f$ the sets $\{g : g \succsim f\}$ and $\{g : f \succsim g\}$ are closed in $\mathbb{R}^S$;
- *sign-comonotonic tradeoff consistency*: for all states $i, j$, all $\alpha, \beta, \gamma, \delta \in \mathbb{R}$ and all acts $f, g, f', g'$, if $\alpha_i f \precsim \beta_i g$, $\gamma_i f \succsim \delta_i g$ and $\alpha_j f' \succsim \beta_j g'$, then $\gamma_j f' \succsim \delta_j g'$, provided that the four acts $\alpha_i f, \beta_i g, \gamma_i f, \delta_i g$ lie in one sign-comonotonic set and the four acts $\alpha_j f', \beta_j g', \gamma_j f', \delta_j g'$ lie in one sign-comonotonic set.

**Theorem (Wakker–Tversky 1993, Theorem 6.3 with Observation 8.1).** For a relation $\succsim$ on $\mathbb{R}^S$ the following are equivalent:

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
- Independence on sign-comonotonic sets: each $C_{\rho,k}$ is a closed convex cone in $\mathbb{R}^S$ on which the outcomes can be varied state by state within the rank and sign constraints. Setting $f = g = h$, $\beta = \alpha$, $\delta = \gamma$ and $i = j$ in sign-comonotonic tradeoff consistency uses reflexivity on the first two premises to yield single-coordinate independence on $C_{\rho,k}$: $\alpha_i f' \succsim \alpha_i g' \implies \gamma_i f' \succsim \gamma_i g'$ whenever all four acts lie in $C_{\rho,k}$. Subset coordinate independence for any $A \subseteq S$ then follows by changing the common coordinates off $A$ one at a time, first up to the coordinatewise maximum $p \vee q$ (highest rank first) and then down to $q$ (lowest rank first), since coordinatewise maxima preserve both rank order and sign so every intermediate act stays in $C_{\rho,k}$ (Wakker–Tversky 1993, Appendix A2, Lemma A2.1, p. 167).
- Mixed sets ($0 < k < n$): here $C_{\rho,k}$ is a product of a rank-ordered set of gains and a rank-ordered set of losses, and [Additive representation on rank-ordered sets](../../ordinal-utility-representation/wakker-additive-representation-rank-ordered-sets.md) gives a continuous, strictly increasing additive representation $\sum_s V_s(f(s))$ on $C_{\rho,k}$, unique up to a common positive affine transformation; this is the two-block result of Chateauneuf and Wakker that Wakker and Tversky (1993, Appendix A2, p. 170) apply to these sets.
- Pure gain and loss cones ($k = n$ and $k = 0$): each is a single rank-ordered set, on which coordinate independence alone does not rule out value functions that diverge at $0$, so the additive helper is not used. Following Wakker and Tversky (1993, Appendix A2, pp. 168–170), use the extra strength of tradeoff consistency instead. On the two-dimensional set of acts that vanish except at the lowest- and highest-ranked states, with a loss at the first and a gain at the second, sign-comonotonic tradeoff consistency reduces to triple cancellation on a full product, and the full-product additive representation theorem (Wakker 1989, Theorem III.6.6(iii)) gives continuous value functions $V^{-}$ on losses and $V^{+}$ on gains with a common unit, normalized by $V^{-}(0) = V^{+}(0) = 0$. On the nonnegative acts the restriction of sign-comonotonic tradeoff consistency is comonotonic tradeoff consistency, and since strong monotonicity makes every state essential, the Choquet expected utility characterization (Wakker–Tversky 1993, Theorem 4.3) gives a representation there whose value function the proportionality lemma (Wakker–Tversky 1993, Appendix A1) makes a positive multiple of $V^{+}$; the nonpositive acts are treated symmetrically with $V^{-}$. This full-product step is distinct from the two-block result used on the mixed sets.
- Sufficiency across sets: use tradeoff consistency across sign-comonotonic sets and the proportionality lemma to make every $V_s$ a positive multiple $\pi_s v$ of one continuous function $v$ with $v(0) = 0$.
- Glue the sets: show that the decision weights on overlapping sign-comonotonic sets come from capacities $W^{+}$ on gain ranks and $W^{-}$ on loss ranks, that the resulting functional represents $\succsim$ through certainty equivalents, and derive uniqueness (Wakker–Tversky 1993, Lemmas A2.3–A2.4, pp. 170–171). Wakker and Tversky use gain-loss consistency only in Lemma A2.3; for $n \ge 3$ it is implied by strong monotonicity and the other conditions (Wakker–Tversky 1993, Observation 8.1, p. 160, proved in Appendix A3).

## Remarks

The source's claims beyond the statement above.

Tversky and Kahneman (1992) set out the cumulative functional, with gains and losses weighted separately, in their Section 1.1 (from p. 299) and analyze it axiomatically in their Appendix (from p. 317), whose Theorem 2 (p. 319) uses a double-matching condition. By Observation 8.1 of Wakker and Tversky (1993, p. 160), that condition is redundant in part (c) of Theorem 2 of Tversky and Kahneman as soon as there are at least three states and strong monotonicity holds.

## Sources

- Peter Wakker and Amos Tversky, *An axiomatization of cumulative prospect theory*, *Journal of Risk and Uncertainty* 7(2):147–175, 1993, [doi:10.1007/bf01065812](https://doi.org/10.1007/bf01065812), Theorem 4.3 (pp. 155–156), Theorem 6.3 (p. 159), Observation 8.1 (p. 160), which drops gain-loss consistency when $n \ge 3$ and strong monotonicity holds, Appendix A1 (the proportionality lemma, p. 166), Appendix A2 (proof of Theorem 6.3, pp. 167–171: Lemma A2.1, p. 167; the full-product step for the pure gain and loss cones, pp. 168–169; the two-block step for mixed sets, p. 170) and Appendix A3 (p. 171).
- Amos Tversky and Daniel Kahneman, *Advances in prospect theory: Cumulative representation of uncertainty*, *Journal of Risk and Uncertainty* 5(4):297–323, 1992, [doi:10.1007/bf00122574](https://doi.org/10.1007/bf00122574), Section 1.1 (the cumulative functional, from p. 299) and the Appendix (axiomatic analysis, from p. 317; Theorem 2, p. 319).
- Alain Chateauneuf and Peter Wakker, *From local to global additive representation*, *Journal of Mathematical Economics* 22:523–545, 1993, [doi:10.1016/0304-4068(93)90002-3](https://doi.org/10.1016/0304-4068(93)90002-3), Appendix C, Theorem C.6 (p. 543, products of two rank-ordered sets) and Corollary C.5 (p. 542, a single rank-ordered set without its extreme alternatives).
- Peter P. Wakker, *Additive Representations of Preferences*, Theory and Decision Library, Springer, 1989, [doi:10.1007/978-94-015-7815-8](https://doi.org/10.1007/978-94-015-7815-8), Theorem III.6.6(iii) (additive representation on full product sets) and Theorem VI.5.1 (comonotonic tradeoff consistency), as cited in Wakker and Tversky 1993, pp. 155 and 168–170 (not read; unverified).
- Gerard Debreu, *Topological methods in cardinal utility theory*, in *Mathematical Methods in the Social Sciences* (1960), reprinted in *Mathematical Economics: Twenty Papers of Gerard Debreu*, Cambridge University Press, pp. 120–132, [doi:10.1017/ccol052123736x.010](https://doi.org/10.1017/ccol052123736x.010), Theorem 3 (additive representation with at least three essential components) (not read; unverified).
- Peter C. Fishburn, *Utility Theory for Decision Making*, Wiley, 1970, [DTIC AD0708563](https://apps.dtic.mil/sti/pdfs/AD0708563.pdf), Section 5.4, Theorem 5.5, pp. 71–72 (Debreu's additive representation for $n \ge 3$ connected separable factors that are all essential, with continuous additive value functions unique up to similar positive linear transformations).
