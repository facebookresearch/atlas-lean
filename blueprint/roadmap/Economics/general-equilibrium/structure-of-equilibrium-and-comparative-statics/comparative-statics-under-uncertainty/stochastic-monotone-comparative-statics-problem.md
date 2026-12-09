# Stochastic monotone comparative statics problem

Order `$\mathbb{R}^k$` coordinatewise, with `$x \vee y$` and `$x \wedge y$` the coordinatewise maximum and minimum.

- A set `$A$` is _greater than_ a set `$B$` in the _strong set order_, `$A \succeq B$`, if `$a \vee b \in A$` and `$a \wedge b \in B$` for all `$a \in A$` and `$b \in B$`; a set `$A$` is a _sublattice_ if `$A \succeq A$`. A set-valued map `$t \mapsto A(t)$` on a subset of `$\mathbb{R}$` is _nondecreasing_ in the strong set order if `$A(t_H) \succeq A(t_L)$` whenever `$t_H > t_L$`.
- A function `$h \ge 0$` on a product `$Y \subseteq \mathbb{R}^k$` of subsets of `$\mathbb{R}$` is _log-supermodular_ if `$h(y \vee y')\, h(y \wedge y') \ge h(y)\, h(y')$` for all `$y, y' \in Y$`.

Let `$\Theta \subseteq \mathbb{R}$`, let `$X = X_1 \times \dots \times X_n$` and `$S = S_1 \times \dots \times S_m$` with each `$X_i, S_k \subseteq \mathbb{R}$`, and let `$\mu$` be a nonnegative `$\sigma$`-finite product measure on `$S$`. Measurability uses the induced Borel sigma-algebras on the coordinate subsets and `$\Theta$`, and the product sigma-algebras on product domains. For bounded measurable `$u : X \times S \to \mathbb{R}$` and `$f : S \times \Theta \to \mathbb{R}$` with each `$f(\cdot\,; \theta)$` `$\mu$`-integrable (footnote 7 of the source assumes the integrability that its integrals need), set

$$U(x, \theta) = \int_S u(x, s)\, f(s; \theta)\, d\mu(s).$$

- `$f \ge 0$` is _log-supermodular in_ _`$(s, \theta)$`_ _`$\mu$`__-almost everywhere_ if for all `$\theta, \theta' \in \Theta$` the inequality

$$f(s \vee s'; \max(\theta,\theta'))\, f(s \wedge s'; \min(\theta,\theta')) \ge f(s; \theta)\, f(s'; \theta')$$

holds for `$(\mu \otimes \mu)$`-almost every `$(s, s') \in S \times S$`; likewise `$u \ge 0$` is log-supermodular `$\mu$`-almost everywhere if for all `$x, x' \in X$` the inequality

$$u(x \vee x', s \vee s')\, u(x \wedge x', s \wedge s') \ge u(x, s)\, u(x', s')$$

holds for `$(\mu\otimes\mu)$`-almost every `$(s, s')$`.

- _(MCS) holds_ for `$u$` and `$f$` if `$x^*(\theta, B) = \operatorname{arg\,max}_{x \in B} U(x, \theta)$` is nondecreasing in `$\theta$` and `$B$`: `$x^*(\theta_H, B_H) \succeq x^*(\theta_L, B_L)$` whenever `$\theta_H \ge \theta_L$` in `$\Theta$` and `$B_H \succeq B_L$` are sublattices of `$X$`. Empty sets are allowed; the empty set is both greater and smaller than any set in the strong set order.

## Sources

- S. Athey, "Monotone comparative statics under uncertainty", *The Quarterly Journal of Economics* 117(1):187–223, 2002, <https://doi.org/10.1162/003355302753399481>: Section II.A (the problem and (MCS), footnotes 6–8, Definitions 1–3), Section II.C (Lemmas 1–4, footnotes 17–19, Theorem 1). The source assumes integrability "whenever integrals appear" (footnote 7); this page makes it explicit as integrability of each $f(\cdot\,;\theta)$, and spells out the almost-everywhere convention of footnote 17 for both functions.
