# Valuation of defaultable securities under a survival measure

Let $(\Omega, \mathcal{F}, \mathbb{F} = (\mathcal{F}_t)_{t \ge 0}, P)$ be a filtered probability space satisfying the usual conditions. A locally riskless savings account $B_t = \exp(\int_0^t r_s \, ds)$, with a positive adapted interest rate $r$, is traded, and $P$ is an equivalent martingale measure for the market with $B$ as numéraire. The default time $\tau : \Omega \to (0, \infty]$ is a totally inaccessible $\mathbb{F}$-stopping time whose default indicator $\mathbf{1}_{\{\tau \le t\}}$ has compensator $A_t = \int_0^{t \wedge \tau} \lambda_s \, ds$ for a strictly positive adapted *intensity* $\lambda$, so that $\mathbf{1}_{\{\tau \le t\}} - A_t$ is a uniformly integrable martingale. Assume $E[\exp(q \int_0^\vartheta \lambda_t \, dt)] < \infty$ for some non-random $\vartheta > 0$ and $q \ge 1$.

A defaultable security matures at a non-random $T \le \vartheta$, pays an $\mathcal{F}_T$-measurable amount $X$ at $T$ if $\tau > T$, and pays $R_\tau$ at default if $\tau \le T$, where $R$ is predictable and $E[|X|^p] + E[\sup_{t \ge 0} |R_t|^p] < \infty$ for some $p \in [1, \infty)$. Security prices are ex-dividend.

**Theorem.** Let $\Lambda_t = \exp(\int_0^t \lambda_s \, ds)$ and define the probability measure $P'$, absolutely continuous with respect to $P$, by

$$
\frac{dP'}{dP}\Big|_{\mathcal{F}_t} = \mathbf{1}_{\{\tau > t \wedge T\}} \Lambda_{t \wedge T}.
$$

Let $\mathbb{F}'$ be the augmentation of $\mathbb{F}$ by the $P'$-null sets. Then the ex-dividend price of the security is uniquely given by

$$
S_t = \mathbf{1}_{\{t < T\}} \mathbf{1}_{\{t < \tau\}} \, E'\Big[ \frac{\Lambda_t B_t}{\Lambda_T B_T} X + \int_t^T \frac{\Lambda_t B_t}{\Lambda_s B_s} R_s \lambda_s \, ds \;\Big|\; \mathcal{F}'_t \Big].
$$

For the relation to the classical risk-neutral valuation with discount rate $r + \lambda$, and for examples, see Section 1 of the source.

## Depends on

- [Conditional expectation given a σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md): conditional expectations.

## Proof depends on

- Conditional expectation given a σ-field, linked under Depends on: conditional expectations under the two measures.
- [Tower property of conditional expectation](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/tower-property/tower-property.md): the law of iterated expectations in the proof of Theorem 1.
- [Compensated default integrals are uniformly integrable martingales](compensated-default-integrals-are-uniformly-integrable-martingales.md): the martingale property of the recovery integral, which turns the price into an expectation of discounted payoffs (Lemma A.1).
- [Survival density is a uniformly integrable martingale](survival-density-is-a-uniformly-integrable-martingale.md): $P'$ is a probability measure with density process $Z$ (Lemma A.2).
- [Bayes formula for an absolutely continuous change of measure](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/bayes-formula-for-an-absolutely-continuous-change-of-measure.md): conditional expectations under $P'$ (Lemma A.3).

## Sources

- P. Collin-Dufresne, R. Goldstein and J. Hugonnier, “A general formula for valuing defaultable securities”, *Econometrica* 72(5) (2004), 1377–1407, <https://doi.org/10.1111/j.1468-0262.2004.00538.x>; published version hosted by the third author's laboratory: <https://www.epfl.ch/labs/sfi-jh/wp-content/uploads/2019/07/formula.pdf>: Section 2 (information structure, default time (2.1)–(2.3), financial market), Section 3.1 (valuation formula (3.1)–(3.3) and Theorem 1 with (3.4)–(3.6)) and Section 1 (the no-jump condition and the examples).
