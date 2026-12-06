# Profile-likelihood confidence sets and profile-wise prediction intervals

Let $\Theta = \Psi \times \Omega$ be a parameter set split into an interest parameter $\psi \in \Psi$ and a nuisance parameter $\omega \in \Omega$, where $\Psi$ and $\Omega$ are arbitrary sets. For each $\theta$ let $\Pr_\theta$ be a probability law of the data $y$, and let $\ell(\theta \mid y)$ be a real log-likelihood. Let $\hat\ell(\theta) = \ell(\theta\mid y) - \sup_{\theta'}\ell(\theta'\mid y)$ be the normalized log-likelihood, where the supremum of a set that is not bounded above is read as $0$. For a real number $\Delta$ let $\ell^* = -\Delta/2$, let $\mathcal C(y) = \{\theta : \hat\ell(\theta) \ge \ell^*\}$ be the full-likelihood confidence set and, for a model prediction $f(\theta)$, let $\mathcal P(y) = \{f(\theta) : \theta \in \mathcal C(y)\}$ be the full-likelihood prediction set.

**Proposition (coverage transfer).** For every data-generating parameter $\theta_0$, $\Pr_{\theta_0}\bigl(f(\theta_0) \in \mathcal P\bigr) \ge \Pr_{\theta_0}\bigl(\theta_0 \in \mathcal C\bigr)$. Moreover, if $\Delta \ge 0$ and $\ell(\cdot \mid y)$ is bounded above and attains its maximum at some $\hat\theta$, then $\hat\theta \in \mathcal C(y)$, so $\mathcal P(y)$ is nonempty.

## Expansion

The source also uses profile objects. With $\hat\ell_p(\psi) = \sup_{\omega} \hat\ell(\psi, \omega)$ the profile log-likelihood and $\Omega^*(\psi)$ the set of nuisance values attaining it, the profile confidence set is $\mathcal C^\psi = \{\psi : \hat\ell_p(\psi) \ge \ell^*\}$, and the profile-wise prediction set for the partition $(\psi, \omega)$ is $\mathcal P^\psi = \{f(\psi, \omega) : \psi \in \mathcal C^\psi,\ \omega \in \Omega^*(\psi)\}$. The profile-wise analysis takes the union of such sets over a family of interest parameters, for instance all pairs of components.

The inclusion of events $\{\theta_0 \in \mathcal C\} \subseteq \{f(\theta_0) \in \mathcal P\}$ gives the coverage bound. In the source's setting (see Remarks), under non-identifiability, $\mathcal C_q$ is typically unbounded along directions on which the likelihood is flat (in the source's simulations the likelihood-ratio sets were conservative there, unlike Wald-type intervals; this is an empirical finding for those models, not a general theorem), but $\mathcal P_q$ can still be narrow when the prediction depends only on identifiable combinations of parameters. Profile-wise sets trade coverage for computation: each $\mathcal P_q^\psi$ requires optimization over $\omega$ only on a grid of values of $\psi$, and the union over bivariate profiles approximates $\mathcal P_q$. The [logistic model with harvesting](../../../../logistic-growth-equation/structural-non-identifiability-of-logistic-growth-with-harvesting.md) is an example, not a prerequisite: for it Simpson and Maclaren (2024, Fig. 5) report that the bivariate PWA union closely matches the full-likelihood prediction interval and that $\mathcal C_{0.95}$ covered the true parameter in 4,900 of 5,000 simulated data sets ($98\%$), above nominal because of the flat likelihood.

## Remarks

The source's setting is a special case (Simpson and Maclaren 2024, Sections 2.2–2.3): $\Theta \subseteq \mathbb R^p$, $\ell(\cdot \mid y)$ with finite supremum, and $\Delta = \Delta_{q,p}$ the $q$-quantile of the $\chi^2_p$ distribution for a level $q \in (0, 1)$, so that $\mathcal C$ and $\mathcal P$ are the source's $\mathcal C_q$ and $\mathcal P_q$.

## Sources

- M. J. Simpson and O. J. Maclaren, "Making predictions using poorly identified mathematical models", Bulletin of Mathematical Biology (2024), <https://doi.org/10.1007/s11538-024-01294-0>, PMCID PMC11129983 (equations (8)–(10) and Sections 2.2–2.3).
