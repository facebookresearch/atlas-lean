# InfoNCE lower bound on mutual information

Let $P$ be a joint probability law on $\mathcal X\times\mathcal Y$ with marginals $P_X,P_Y$,
where $\mathcal X$ and $\mathcal Y$ are measurable spaces. Assume $P\ll P_X\otimes P_Y$.
Take $K\ge 1$ independent pairs with law $P$ and any measurable critic
$f:\mathcal X\times\mathcal Y\to\mathbb R$ for which the log ratios in the InfoNCE objective
are integrable. Then

$$
I_{\mathrm{NCE},K}(P,f)\le I_{\mathrm{nats}}(X;Y)
= D_{\mathrm{KL}}(P\,\|\,P_X\otimes P_Y).
$$

Here $(X,Y)$ has law $P$. Compare both sides in the extended reals $[-\infty,+\infty]$:
embed the signed real objective unchanged, and retain $+\infty$ when the divergence is infinite.
Mutual information is in nats, that is, $\ln 2$ times its value in bits.
The right side is $+\infty$ if $\log(dP/d(P_X\otimes P_Y))$ is not integrable under $P$.

## Depends on

- [InfoNCE objective](infonce-objective.md)
- [Mutual information of a joint probability measure](../../../../InformationTheory/entropy-and-mutual-information/conditional-entropy-and-mutual-information/measure-mutual-information.md)
- [Relative entropy of measures](../../../../InformationTheory/entropy-and-mutual-information/shannon-entropy-and-kullback-leibler-divergence/kl-div.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)

## Proof depends on

- [Measurable functions of independent random variables are independent](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md), keeping the matched pair $(X_i,Y_i)$ intact and projecting every other pair to $Y_j$.
- [Joint law of a finite independent family of random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/joint-distribution-of-independent-variables/map-fun-eq-pi-map.md) for the resulting law $M\otimes P$, with the other candidates first and $M=P_Y^{\otimes(K-1)}$ (the empty product for $K=1$).
- [Kl Div prod prod eq kl Div](../../../../InformationTheory/information-inequalities/gaussian-channels-and-kl-divergence/reference-output-kl-identity/kl-div-prod-prod-eq-kl-div.md) to cancel the common factor $M$ when comparing $M\otimes P$ with $M\otimes(P_X\otimes P_Y)$.
- [Mean of the InfoNCE ratio under independent sampling](infonce-independent-ratio.md)
- [Donsker–Varadhan inequality, integral form](../../../../InformationTheory/information-inequalities/donsker-varadhan-variational-formula/integral-sub-log-integral-exp-le-integra.md)
- [Additivity of the integral of integrable functions](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/additivity-of-the-integral/integral-add.md)

## Sources

- B. Poole, S. Ozair, A. van den Oord, A. A. Alemi and G. Tucker, [*On Variational Bounds of Mutual Information*](https://proceedings.mlr.press/v97/poole19a/poole19a.pdf), ICML 2019, PMLR 97, §1, p. 5171 (mutual information), §2.2, p. 5173, equations (5)–(7) (variational bounds), and §2.3, p. 5174, equations (8)–(10) (independent extra samples and the InfoNCE bound).
- For the units, `InformationTheory.measureMutualInformation` in `library/MathlibExt/InformationTheory/ConditionalEntropy.lean` and `ofReal_log_two_mul_measureMutualInformation` in `library/MathlibExt/InformationTheory/ReferenceOutputKL.lean`. For the infinite value, [Mathlib, `InformationTheory.klDiv` and `InformationTheory.klDiv_of_not_integrable`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/InformationTheory/KullbackLeibler/Basic.lean#L55-L70).
