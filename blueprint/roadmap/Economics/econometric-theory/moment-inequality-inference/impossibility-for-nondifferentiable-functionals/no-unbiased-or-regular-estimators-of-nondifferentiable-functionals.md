# No locally asymptotically unbiased or regular estimators of a nondifferentiable function of the parameter

Let $Y_1, \dots, Y_n$ be independent and identically distributed with law $P_\theta$, $\theta \in \Theta$, a nonempty open subset of $\mathbb R^k$, on a sample space $\mathcal Y$, and fix $\theta_0 \in \Theta$.

*Assumption 1.* (a) The model is differentiable in quadratic mean at $\theta_0$: there is a function $s : \mathcal Y \to \mathbb R^k$, the score, with

$$
\int \Bigl[ dP^{1/2}_{\theta_0 + h} - dP^{1/2}_{\theta_0} - \tfrac12\, h' s\, dP^{1/2}_{\theta_0} \Bigr]^2 = o(\|h\|^2) \quad \text{as } h \to 0;
$$

(b) the Fisher information $J_0 = E_{\theta_0}[s s']$ is nonsingular.

*Assumption 2.* The function $\kappa : \Theta \to \mathbb R$ has one-sided directional derivatives

$$
\dot\kappa(h) = \lim_{t \downarrow 0} \{\kappa(\theta_0 + t h) - \kappa(\theta_0)\} / t
$$

in all directions $h \in \mathbb R^k$.

Put $\theta_{n,h} = \theta_0 + h / \sqrt n$. An estimator sequence $T_n : \mathcal Y^n \to \mathbb R$ has limit laws $L_h$ if $\sqrt n\, (T_n - \kappa(\theta_{n,h}))$ converges weakly to $L_h$ under $\theta_{n,h}$ for every $h$. It is *regular* if $L_h$ does not depend on $h$; *locally asymptotically unbiased* if every $L_h$ has expectation $0$; and *locally asymptotically $\alpha$-quantile unbiased* if $L_h\{(-\infty, 0]\} = \alpha$ for every $h$.

This page calls $\kappa$ *differentiable at $\theta_0$* when the directional derivative of Assumption 2 is linear, $\dot\kappa(h) = \dot\kappa' h$ for some $\dot\kappa \in \mathbb R^k$, and states the theorem in that sense.

**Theorem.** Under Assumptions 1 and 2, if $\dot\kappa$ is not linear, then:

1. there is no locally asymptotically unbiased estimator sequence for $\kappa$;
2. there is no regular estimator sequence for $\kappa$;
3. for every $\alpha \in (0, 1)$, there is no locally asymptotically $\alpha$-quantile unbiased estimator sequence $T_n$ for $\kappa$ such that $\sqrt n\, (T_n - \kappa(\theta_0))$ converges weakly under $\theta_0$ to a law $L_0$ whose distribution function has a positive derivative at $0$.

## Expansion

Statement prerequisites:

- [An unbiased estimator of a positively homogeneous estimand in the normal shift model forces linearity](unbiased-estimation-in-the-normal-shift-model-forces-linearity.md)

Proof prerequisites:

No page prerequisites beyond those under Depends on.

## Sources

- K. Hirano and J. R. Porter, "Impossibility results for nondifferentiable functionals", *Econometrica* 80(4):1769–1790, 2012, <https://doi.org/10.3982/ECTA8681>: Section 3.1 (model (1), Assumptions 1–2 and the estimator properties), Section 3.2 (the limit experiment and Proposition 1) and Theorem 2.
