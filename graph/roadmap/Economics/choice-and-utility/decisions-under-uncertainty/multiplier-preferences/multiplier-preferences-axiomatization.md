# Axiomatization of multiplier preferences

*Setting.* Let $S$ be a set of states with a $\sigma$-algebra $\Sigma$. $\Delta(S)$ is the set of finitely additive probabilities on $(S, \Sigma)$, $\Delta^\sigma(S)$ the countably additive ones, and $\Delta^\sigma(q)$ those absolutely continuous with respect to $q \in \Delta^\sigma(S)$. $Z$ is a set of consequences and $\Delta(Z)$ the set of simple lotteries on $Z$, mixed pointwise. An *act* is a finite-valued $\Sigma$-measurable $f : S \to \Delta(Z)$; acts are mixed statewise, lotteries are identified with constant acts, and $fEh$ is the act equal to $f$ on $E$ and to $h$ off $E$. For $q \in \Delta^\sigma(S)$ the *relative entropy* is $R(p \,\|\, q) = \int_S \log\frac{dp}{dq}\, dp$ if $p \in \Delta^\sigma(q)$ and $+\infty$ otherwise. A preference $\succsim$ on acts has a *multiplier representation* $(\theta, u, q)$ if it is represented by

$$V(f) = \min_{p \in \Delta(S)} \Big( \int_S u(f(s))\, dp(s) + \theta R(p \,\|\, q) \Big)$$

with $u : \Delta(Z) \to \mathbb R$ nonconstant and affine, $\theta \in (0, \infty]$ (with $0 \cdot \infty = 0$) and $q \in \Delta^\sigma(S)$.

The axioms, for all acts $f, g, h, h'$, lotteries $\pi, \pi'$ and $\alpha \in (0, 1)$:

- A1 (weak order): $\succsim$ is complete and transitive.
- A2 (weak certainty independence): $\alpha f + (1-\alpha)\pi \succsim \alpha g + (1-\alpha)\pi$ implies $\alpha f + (1-\alpha)\pi' \succsim \alpha g + (1-\alpha)\pi'$.
- A3 (continuity): $\{\beta \in [0,1] : \beta f + (1-\beta) g \succsim h\}$ and $\{\beta \in [0,1] : h \succsim \beta f + (1-\beta) g\}$ are closed.
- A4 (monotonicity): $f(s) \succsim g(s)$ for all $s$ implies $f \succsim g$.
- A5 (uncertainty aversion): $f \sim g$ implies $\alpha f + (1-\alpha) g \succsim f$.
- A6 (nondegeneracy): $f \succ g$ for some acts.
- A8 (weak monotone continuity): if $E_1 \supseteq E_2 \supseteq \cdots$ in $\Sigma$ with $\bigcap_n E_n = \emptyset$ and $f \succ g$, then $\pi E_{n_0} f \succ g$ for some $n_0$.
- P2 (sure-thing principle): for every $E \in \Sigma$, $fEh \succsim gEh$ implies $fEh' \succsim gEh'$.

An event $E$ is *nonnull* if $fEh \succ gEh$ for some acts $f, g, h$.

**Theorem.** Suppose $S$ has at least three disjoint nonnull events. Then $\succsim$ satisfies A1–A6, A8 and P2 if and only if it has a multiplier representation. Two triples $(\theta', u', q')$ and $(\theta'', u'', q'')$ represent the same multiplier preference if and only if $q' = q''$ and there are $\alpha > 0$ and $\beta \in \mathbb R$ with $u' = \alpha u'' + \beta$ and $\theta' = \alpha\theta''$.

*Formalization note.* The Lean statement makes several conventions precise. Finitely additive probabilities are nonnegative normalized additive contents on measurable events, extended by zero off $\Sigma$, and the integral of a real simple function is the sum of each value times the probability of its fiber. Relative entropy is the extended Kullback–Leibler divergence, infinite also when the log-likelihood ratio is not integrable. A multiplier representation requires a real-valued representing function whose minimum over all finitely additive probabilities is attained for every act, with $f \succsim g$ if and only if $V(f) \ge V(g)$. The identification clause compares one representing triple with another triple satisfying the parameter conditions, and the affine relation $u' = \alpha u'' + \beta$ holds pointwise.

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

## Sources

- T. Strzalecki, "Axiomatic foundations of multiplier preferences", *Econometrica* 79(1) (2011), 47–73, <https://doi.org/10.3982/ECTA8155>, Section 2.1 (setup and spaces of measures, acts), Definitions 1–2 (relative entropy, multiplier representation), Section 3.1 (Axioms A1–A6, A8), Section 3.2 (Axiom P2, Definition 3, Theorem 1).
