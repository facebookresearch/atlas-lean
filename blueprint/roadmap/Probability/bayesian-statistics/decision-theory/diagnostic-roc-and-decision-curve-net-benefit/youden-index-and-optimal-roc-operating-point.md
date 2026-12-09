# Youden's index and optimal ROC operating point

Youden's index equals the maximum vertical height of the ROC curve above the chance diagonal, attains the total variation distance between class laws when the likelihood ratio is strictly monotone on a common open support, and maximizes net benefit at the prevalence threshold $p_t = \pi$.

**Theorem.** Let $D \in \{0, 1\}$ have prevalence $\pi = \mathbb{P}(D = 1) \in (0, 1)$, and let $X$ be a real-valued biomarker with class-conditional laws $P_1(A) = \mathbb{P}(X \in A \mid D = 1)$ and $P_0(A) = \mathbb{P}(X \in A \mid D = 0)$. For each cutoff $c \in \mathbb{R}$, let $\hat{D}_c = \mathbf{1}_{\{X > c\}}$ have sensitivity $\mathrm{Se}(c) = \mathrm{TPR}(c) = \mathbb{P}(X > c \mid D = 1)$, false-positive rate $\mathrm{FPR}(c) = \mathbb{P}(X > c \mid D = 0)$, and specificity $\mathrm{Sp}(c) = 1 - \mathrm{FPR}(c)$. Define **Youden's index**

$$J := \sup_{c \in \mathbb{R}} \bigl(\mathrm{TPR}(c) - \mathrm{FPR}(c)\bigr) = \sup_{c \in \mathbb{R}} \bigl(\mathrm{Se}(c) + \mathrm{Sp}(c) - 1\bigr).$$

**1. (Range and total variation attainment.)** $0 \le J \le d_{\mathrm{TV}}(P_1, P_0) \le 1$, where $d_{\mathrm{TV}}(P_1, P_0) = \sup_A |P_1(A) - P_0(A)|$. If $P_1$ and $P_0$ are supported on a common open interval $(a, b) \subseteq \mathbb{R}$ with continuous strictly positive densities $f_1, f_0 > 0$ on $(a, b)$ whose likelihood ratio $f_1 / f_0$ is strictly increasing on $(a, b)$ (as in [concave ROC curves](../../../../Biology/epidemiology/epidemic-inference-and-testing/monotone-risk-biomarker-tests/concave-roc-and-monotone-predictive-values.md)), then $f_1 / f_0$ crosses $1$ at a unique point $c^* \in (a, b)$, and $J$ is attained at $c^*$ with $J = d_{\mathrm{TV}}(P_1, P_0)$.

**2. (Prevalence-threshold net-benefit identity.)** Evaluating [decision-curve net benefit](decision-curve-net-benefit.md) at threshold probability $p_t = \pi$ gives

$$\mathrm{NB}(\hat{D}_c; \pi) = \pi\,\bigl(\mathrm{TPR}(c) - \mathrm{FPR}(c)\bigr),$$

so maximizing net benefit at $p_t = \pi$ is identical to maximizing Youden's $J$, attaining $\sup_c \mathrm{NB}(\hat{D}_c; \pi) = \pi J$.

**Proof sketch.** Because $\mathrm{TPR}(c) - \mathrm{FPR}(c) \to 0$ as $c \to +\infty$, we have $J \ge 0$; since $\{X > c\}$ is a measurable event, $P_1(X > c) - P_0(X > c) \le d_{\mathrm{TV}}(P_1, P_0) \le 1$. When $f_1, f_0 > 0$ are continuous on $(a, b)$ with $\int_a^b f_1 = \int_a^b f_0 = 1$ and strictly increasing $f_1 / f_0$, $f_1 - f_0$ cannot stay nonnegative or nonpositive everywhere on $(a, b)$ (otherwise $f_1 \equiv f_0$, contradicting strict monotonicity of $f_1/f_0$). By continuity and strict monotonicity, $f_1 / f_0$ crosses $1$ at a unique $c^* \in (a, b)$, so $\{x \in (a, b) : f_1(x) > f_0(x)\} = (c^*, b)$, where the Scheffé representation $d_{\mathrm{TV}}(P_1, P_0) = P_1(f_1 > f_0) - P_0(f_1 > f_0)$ is attained, proving (1). Substituting $p_t = \pi$ into the net-benefit formula cancels the factor $1 - \pi$ and yields $\pi(\mathrm{TPR}(c) - \mathrm{FPR}(c))$, proving (2).

## Depends on

- [Decision-curve net benefit](decision-curve-net-benefit.md)
- [Concave ROC curves and monotone predictive values](../../../../Biology/epidemiology/epidemic-inference-and-testing/monotone-risk-biomarker-tests/concave-roc-and-monotone-predictive-values.md)

## Proof depends on

- [Decision-curve net benefit](decision-curve-net-benefit.md)

## Sources

- W. J. Youden, "Index for rating diagnostic tests", *Cancer* 3(1) (1950), 32–35, <https://doi.org/10.1002/1097-0142(1950)3:1<32::AID-CNCR2820030106>3.0.CO;2-3>.
- M. S. Pepe, *The Statistical Evaluation of Medical Tests for Classification and Prediction*, Oxford University Press (2003), Chapter 4, <https://www.worldcat.org/oclc/51553312>.
- V. Rousson and T. Zumbrunn, "Decision curve analysis revisited: overall net benefit, relationships to ROC curve analysis, and application to case-control studies", *BMC Medical Informatics and Decision Making* 11 (2011), 45 (net benefit at $p_t = \pi$ equals $\pi J$), <https://doi.org/10.1186/1472-6947-11-45>.
