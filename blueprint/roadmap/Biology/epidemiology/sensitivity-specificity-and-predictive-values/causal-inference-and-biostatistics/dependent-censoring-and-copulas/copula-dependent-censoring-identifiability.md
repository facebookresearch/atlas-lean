# Identifiability of parametric copula models for dependent censoring

In the setting of the [observed-data density](copula-dependent-censoring-observed-density.md), let $F_T \in \{F_{T,\theta_T} : \theta_T \in \Theta_T\}$, $F_C \in \{F_{C,\theta_C} : \theta_C \in \Theta_C\}$ and $\mathcal C \in \{\mathcal C_\theta : \theta \in \Theta\}$ be parametric families, with each density $f_{T,\theta_T}$, $f_{C,\theta_C}$ taken as the derivative of its distribution function at every $t > 0$. Write $u_t = F_{T,\theta_T}(t)$, $v_t = F_{C,\theta_C}(t)$, and let $\max^*$ denote the maximum over $(\theta, \theta_T, \theta_C) \in \Theta \times \Theta_T \times \Theta_C$. Suppose

- **(C1)** for $a \in \{0, \infty\}$: $\lim_{t \to a} f_{T,\theta_{T1}}(t)/f_{T,\theta_{T2}}(t) = 1$ iff $\theta_{T1} = \theta_{T2}$, and likewise for $f_C$;
- **(C2a)** $\min\{\max^* \lim_{t\to 0} h_{T|C,\theta}(u_t \mid v_t),\ \max^* \lim_{t\to\infty} h_{T|C,\theta}(u_t \mid v_t)\} = 0$;
- **(C2b)** the same with $h_{C|T,\theta}(v_t \mid u_t)$.

**Theorem.** Then the density $f_{Y,\Delta}$ determines $(\theta_T, \theta_C)$, and it determines $\theta$ whenever $\theta \mapsto \mathcal C_\theta(u_t, v_t)$, $t \ge 0$, is injective on $\Theta$; so the model is identified.

## Remarks

The source's claims beyond the statement above, with the numbering of the authors' preprint arXiv:2104.06872v1.

- Theorem 3.1, from (C1) and (C2): "Then, model (2.1)-(2.3) is identified." Its proof in the Appendix ends: "Hence, since the copula is unique, it follows that $\theta_1 = \theta_2$."
- Theorem 3.2: "Condition (C1) is satisfied for the families of log-normal, log-Student-t, Weibull, and log-logistic densities."
- Lemma 3.1: "Suppose the generator $\psi$ is differentiable on $(0, 1)$. If $\lim_{v\to 1} \psi'(v) \in (-\infty, 0)$, then $\lim_{t\to\infty} h_{T|C,\theta}(F_{T,\theta_T}(t)|F_{C,\theta_C}(t)) = 1$."
- Theorem 3.3: "Condition (C2) is satisfied for (i) the Frank copula, independently of the marginal distributions and the size of the parameter space $\Theta \times \Theta_T \times \Theta_C$. (ii) the Gumbel copula if $\lim_{t\to 0} \log F_{T,\theta_T}(t)/\log F_{C,\theta_C}(t) \in (0, \infty)$ for all $(\theta_T, \theta_C) \in \Theta_T \times \Theta_C$."
- Theorem 3.4 (Clayton copula), stated after Eq. (3.2): "Suppose that (C1) holds, that $\Theta_T \times \Theta_C$ is such that $\lim_{t\to 0} F_{T,\theta_T}(t)/F_{C,\theta_C}(t)$ is either 0 or $+\infty$ for all $\theta_T \in \Theta_T$ and $\theta_C \in \Theta_C$, and that the copula $C_\theta$ is a Clayton copula with $\theta > 0$. Then, model (2.1)-(2.3) is identified."

## Expansion

By (C2b), at $a = 0$ or $a = \infty$ the factor $1 - h_{C|T}$ in $f_{Y,\Delta}(t, 1)$ tends to $1$, so $\lim_{t \to a} f_{Y,\Delta,\alpha_1}(t, 1)/f_{Y,\Delta,\alpha_2}(t, 1) = \lim_{t\to a} f_{T,\theta_{T1}}(t)/f_{T,\theta_{T2}}(t)$; equality of the observed densities forces this limit to be $1$ and (C1) gives $\theta_{T1} = \theta_{T2}$. Similarly (C2a) identifies $\theta_C$. With both margins known, $F_Y = F_T + F_C - \mathcal C_\theta(F_T, F_C)$ determines $\mathcal C_\theta$ along the curve $t \mapsto (u_t, v_t)$, which pins down $\theta$ under the injectivity hypothesis (the paper's proof appeals to uniqueness of the copula at this step).

## Sources

- C. Czado and I. Van Keilegom, "Dependent censoring based on parametric copulas", *Biometrika* (published online 2022), <https://doi.org/10.1093/biomet/asac067>. Theorems 3.1–3.4, Lemma 3.1 and the proofs in the Appendix.
- C. Czado and I. Van Keilegom, "Dependent censoring based on copulas", preprint, arXiv:2104.06872v1 (2021), <https://arxiv.org/abs/2104.06872v1>, the numbering used for the quotes under Remarks.
