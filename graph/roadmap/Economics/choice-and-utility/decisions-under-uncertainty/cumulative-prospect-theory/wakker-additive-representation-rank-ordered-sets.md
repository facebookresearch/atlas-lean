# Additive representation on rank-ordered sets

Let $n \ge 3$, let $S = \{1, \dots, n\}$, let $\Gamma$ be a connected, separable topological space endowed with a weak order $\succsim_{\Gamma}$, and let $C \subseteq \Gamma^S$ be a rank-ordered (comonotonic) subset of acts for a fixed permutation $\rho$ of $S$, namely the set of $f \in \Gamma^S$ satisfying $f(\rho(1)) \succsim_{\Gamma} f(\rho(2)) \succsim_{\Gamma} \dots \succsim_{\Gamma} f(\rho(n))$ (optionally restricted by sign relative to a reference outcome $0 \in \Gamma$). Suppose $\succsim$ is a binary relation on $C$ with at least three essential coordinates (or, for sign-comonotonic cones in $\mathbb{R}^S$, strong monotonicity).

**Theorem (Wakker 1989).** If $\succsim$ is a continuous weak order on $C$ satisfying comonotonic coordinate independence and comonotonic tradeoff consistency (equivalently, the Thomsen / hexagon condition on every comonotonic Cartesian sub-product), then there exist continuous functions $V_s\colon \Gamma_s \to \mathbb{R}$ ($s \in S$, where $\Gamma_s$ is the $s$-th projection of $C$) such that

$$f \succsim g \iff \sum_{s \in S} V_s\bigl(f(s)\bigr) \ge \sum_{s \in S} V_s\bigl(g(s)\bigr) \qquad \text{for all } f, g \in C.$$

Moreover, when at least two coordinates are essential, the additive representation $f \mapsto \sum_{s \in S} V_s(f(s))$ is unique up to a common positive affine transformation.

## Depends on

- [Rational preference relation](../../preference-relations-and-choice/preference.md)
- [Utility representation of a preference](../../ordinal-utility-representation/represents.md)

## Expansion

- Cover $C$ by comonotonic Cartesian products $E_h = \prod_{s \in S} E_s^h \subseteq C$ anchored at interior acts $h \in C$, endow each $E_s^h$ with the order topology induced by $\succsim_{\Gamma}$, and verify connectedness, separability and product-topology continuity (Wakker 1989 JME, Lemmas 7.2–7.4).
- Apply Debreu's (1960, Theorem 3) topological additive-representation theorem on each Cartesian product $E_h$ with at least three essential coordinates to obtain local continuous additive value functions $(V_s^h)_{s \in S}$, unique up to positive affine transformations (Wakker 1989 JME, Proposition 7.1).
- Use comonotonic coordinate independence and tradeoff consistency on overlaps $E_h \cap E_{h'}$ to rescale and glue the local functions into a single global continuous additive representation $\sum_{s \in S} V_s(f(s))$ on $C$ (Wakker 1989 JME, Section 7.2, Lemma 7.5; Wakker 1989, Theorem III.6.6).

## Sources

- Peter P. Wakker, *Additive Representations of Preferences*, Theory and Decision Library, Springer, 1989, [doi:10.1007/978-94-015-7815-8](https://doi.org/10.1007/978-94-015-7815-8), Theorem III.6.6 (additive representation on rank-ordered sets, as applied in Wakker and Tversky 1993, Appendix A2).
- Peter Wakker, "Continuous subjective expected utility with non-additive probabilities", *Journal of Mathematical Economics* 18(1):1–27, 1989, [doi:10.1016/0304-4068(89)90002-5](https://doi.org/10.1016/0304-4068(89)90002-5), Section 7 (Proposition 7.1 and Lemma 7.5, pp. 13–15, applying Debreu 1960 Theorem 3 to comonotonic Cartesian products $E_h$ and gluing on $C_{\mathrm{id}}$).
- Gerard Debreu, "Topological methods in cardinal utility theory", in *Mathematical Methods in the Social Sciences* (1960), reprinted in *Mathematical Economics: Twenty Papers of Gerard Debreu*, Cambridge University Press, pp. 120–132, [doi:10.1017/ccol052123736x.010](https://doi.org/10.1017/ccol052123736x.010), Theorem 3 (additive representation on connected separable products with at least three essential coordinates).
