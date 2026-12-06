# Convergence of the SIRS epidemic population game under perturbed best response dynamics

**Agents and learning rule.** Agents choose among $n$ strategies; strategy $\ell$ induces transmission rate $\vec\beta_\ell>0$, with $\vec\beta_1<\dots<\vec\beta_n$. The population state $x(t)$ lies in the simplex $\mathbb X=\{x\in[0,1]^n:\sum_ix_i=1\}$ and the mean transmission rate is $\mathcal B(t)=\vec\beta^{\top}x(t)$. Strategy costs $c_\ell(I)$ depend continuously on the infectious fraction $I$, with $c_1(I)>\dots>c_n(I)$, and $\tilde c_i(I)=c_i(I)-c_n(I)$. The payoff is $p=r-c(I)$ for a planner-chosen reward vector $r$. Under perturbed best response (PBR) the choice function is

$$C(p)=\operatorname{arg\,max}_{z\in\operatorname{int}\mathbb X}\big(z^{\top}p-Q(z)\big),$$

where the admissible perturbation $Q:\operatorname{int}\mathbb X\to\mathbb R$ is $C^2$, strictly convex on the tangent space of $\mathbb X$, and its gradient along $\mathbb X$ has $\|\nabla Q(z)\|\to\infty$ as $\min_iz_i\to0$; the logit rule $C_i(p)=e^{p_i/\mu}/\sum_\ell e^{p_\ell/\mu}$ corresponds to $Q(x)=\mu\sum_ix_i\ln x_i$, $\mu>0$. The PBR evolutionary dynamics are $\dot x=C(p)-x$.

**Epidemic and payoff mechanism.** The normalized SIRS model is

$$\dot I=\big(\mathcal B(1-I-R)-\sigma\big)I,\qquad \dot R=\gamma I-\omega R,\qquad \sigma=\gamma+\theta,\quad \omega=\psi+\theta,$$

with recovery rate $\gamma>0$, waning rate $\psi\ge0$ and birth rate $\theta\ge0$, and $\omega>0$; put $\eta=\omega/(\omega+\gamma)$. For a target $\bar\beta$ with $\max(\sigma,\vec\beta_1)<\bar\beta<\vec\beta_n$ and stationary reward $\bar r\in\mathbb R^n_{\ge0}$, let $\bar I=\eta(1-\sigma/\bar\beta)$, $\hat I=\eta(1-\sigma/\mathcal B)$, $\hat R=(1-\eta)(1-\sigma/\mathcal B)$. The planner's scalar state $q$ and reward are

$$\dot q=\kappa\Big((\hat I-I)+\eta(\ln I-\ln\hat I)+\upsilon^2(\bar\beta-\mathcal B)+\frac{\mathcal B}{\gamma}(R-\hat R)(1-\eta-R)\Big),\qquad r=q\vec\beta+\bar r+\tilde c(I)-\tilde c(\bar I),$$

with gains $\kappa,\upsilon>0$.

**Optimal endemic transmission rate.** Given a budget $c^*>0$, $\beta^*$ is the minimum of $\beta$ over $\beta\in(\sigma,\vec\beta_n)$, $r\in\mathbb R^n_{\ge0}$, $I\in[0,1]$ subject to $r^{\top}C(r-\tilde c(I))\le c^*$, $\beta=\vec\beta^{\top}C(r-\tilde c(I))$ and $I=\eta(1-\sigma/\beta)$; suppose the minimum is attained, at $(\beta^*,r^*,I^*)$.

**Theorem (global convergence).** Suppose $\mathcal B(t)\ge\mathcal B_{\min}$ for all $t\ge0$, for some $\sigma<\mathcal B_{\min}<\bar\beta$. Then for the closed loop of the SIRS model, the PBR dynamics and the payoff mechanism, from any $I(0)\in(0,1]$, $R(0)\in[0,1-I(0)]$, $x(0)\in\mathbb X$, $q(0)\in\mathbb R$:

1. $q(t)\to\bar q$ and $\mathcal B(t)\to\bar\beta$, where $\bar q$ is the unique solution of $\bar\beta=\vec\beta^{\top}C(\bar q\vec\beta+\bar r-\tilde c(\bar I))$;
2. $I(t)\to\eta(1-\sigma/\bar\beta)$, $R(t)\to(1-\eta)(1-\sigma/\bar\beta)$ and $x(t)\to C(\bar q\vec\beta+\bar r-\tilde c(\bar I))$.

**Corollary (budget-optimal endemic state).** With $\bar r=r^*$ and $\bar\beta=\beta^*$ (and $\sigma<\mathcal B_{\min}<\beta^*$), $\mathcal B(t)\to\beta^*$, $I(t)\to I^*$ and $r(t)\to r^*$, and the long-run average reward satisfies $r^{*\top}C(r^*-\tilde c(I^*))\le c^*$.

**Local rate.** For the logit rule and $\upsilon$ small enough the closed loop is locally exponentially stable.

## Remarks

The source calls $\gamma$, $\psi$ and $\theta$ the daily recovery rate, the daily rate at which recovered individuals become susceptible, and the daily birth rate (Section I-B), and leaves their signs implicit; its payoff mechanism divides by $\gamma$ and takes $\ln\hat I$ with $\hat I=\eta(1-\sigma/\mathcal B)$, which needs $\eta>0$, that is $\omega>0$ (Section III, (12a)). Its perturbation is defined on $\operatorname{int}(\mathbb X)$, with the conditions (7a) on the tangent space of $\mathbb X$ and (7b) $\lim_{z_{\min}\to0}\|\nabla Q(z)\|^2=\infty$ (Section I-B), so its gradient is taken along $\mathbb X$. Its Definition 1 determines $\beta^*$ as the minimum value of its problem (9) (Section I-C), and its Corollary 1 supposes $\bar r$ and $\bar\beta$ "are determined as the optimal solution to" (9) (Section III-A); the source leaves implicit that the minimum is attained.

The source states its Theorem 1 "with the parameters $\bar\beta\in(\sigma,\vec\beta_n)$" and $\bar r\in\mathbb R^n_{\ge0}$, and concludes that $\lim_{t\to\infty}\mathcal B(t)=\bar\beta$, "where $\bar q$ is a unique solution to" $\bar\beta=\vec\beta^{\top}C(\bar q\vec\beta+\bar r-\tilde c(\bar I))$; its Proposition 1, local exponential stability for the logit rule and small $\upsilon$, is stated for the same closed loop (Section III-A); these claims fail when $\sigma<\bar\beta\le\vec\beta_1$, see the Expansion.

## Expansion

The PBR dynamics are $\delta$-passive with storage function $\mathcal S(x,p)=\max_{z}(z^{\top}p-Q(z))-(x^{\top}p-Q(x))\ge0$, which vanishes exactly at rest points and satisfies $\nabla_x\mathcal S^{\top}\dot x+\nabla_p\mathcal S^{\top}\dot p\le\dot p^{\top}\dot x$. The payoff mechanism is designed so that the epidemic-plus-planner subsystem admits a matching storage function $\mathscr S$ in the scaled variables $(\mathcal BI,\mathcal BR,\mathcal B)$; the sum $\kappa^{-1}\mathcal S+\mathscr S$ is then nonincreasing along trajectories. The source shows directly from this Lyapunov function that $I$ stays bounded away from $0$ and that $\dot x$, $I-\hat I$ and $R-\hat R$ tend to $0$, and then, by the monotonicity of $q\mapsto\vec\beta^{\top}C(q\vec\beta+\bar r-\tilde c(\bar I))$ (its Lemma 2), that $q\to\bar q$ and $\mathcal B\to\bar\beta$ (Appendix B, Parts 1–3). The lower bound $\mathcal B\ge\mathcal B_{\min}>\sigma$ keeps $\ln I-\ln\hat I$ controlled (it holds automatically with $\mathcal B_{\min}=\vec\beta_1$ when $\vec\beta_1>\sigma$). At the budget-optimal design $\bar q=0$, so the reward converges to $r^*$. The same Lyapunov function yields an anytime bound: $I(t)\le\bar I\,\pi_\upsilon(\alpha_\kappa)$ for all $t$, where $\pi_\upsilon(\alpha)=\bar I^{-1}\sup\{I:\mathscr S\le\alpha\}$ and $\alpha_\kappa=\kappa^{-1}\mathcal S(x(0),p(0))+\mathscr S(0)$, so a faster planner (larger $\kappa$) and a smaller weight $\upsilon$ reduce the overshoot of infections after an incentive revision. When the logit noise level $\mu$ is unknown, the source also estimates it from observed strategy choices.

Derived here, not stated in the source: the theorem and the local rate need $\vec\beta_1<\bar\beta$. Take $n=2$, $\vec\beta=(2,4)$, $\sigma=1$, $\bar\beta=\tfrac32$ and $\mathcal B_{\min}=\tfrac54$. Every $x\in\mathbb X$ has $\mathcal B=2x_1+4x_2\ge2$, so $\mathcal B(t)\ge\mathcal B_{\min}$ along every solution, while $C(p)\in\operatorname{int}\mathbb X$ gives $\vec\beta^{\top}C(p)\in(2,4)$ for every $p$: no $\bar q$ solves $\bar\beta=\vec\beta^{\top}C(\bar q\vec\beta+\bar r-\tilde c(\bar I))$, and $\mathcal B(t)\ge2$ does not tend to $\bar\beta$. Nor has the closed loop a rest point: at one with $I>0$, $\dot I=\dot R=0$ give $I=\hat I$ and $R=\hat R$, and then $\dot q=\kappa\upsilon^2(\bar\beta-\mathcal B)<0$. When $\vec\beta_1<\bar\beta<\vec\beta_n$, the map $q\mapsto\vec\beta^{\top}C(q\vec\beta+\bar r-\tilde c(\bar I))$ is continuous and increasing and tends to $\vec\beta_1$ as $q\to-\infty$ and to $\vec\beta_n$ as $q\to\infty$, so $\bar q$ exists and is unique. At the budget-optimal design the condition holds, since $\beta^*=\vec\beta^{\top}C(r^*-\tilde c(I^*))>\vec\beta_1$ with $C(r^*-\tilde c(I^*))\in\operatorname{int}\mathbb X$.

## Sources

- Shinkyu Park, Jair Certorio, Nuno C. Martins, Richard J. La, "Epidemic Population Games and Perturbed Best Response Dynamics", IEEE Transactions on Automatic Control 70 (2025), 6036–6049, <https://doi.org/10.1109/tac.2025.3554601>. Published version of arXiv:2401.15475, cited next; locators there refer to the arXiv version.
- S. Park, J. Certorio, N. C. Martins and R. J. La, "Epidemic population games and perturbed best response dynamics", arXiv:2401.15475v3 (2024), Section I-B (the PBR learning rule with (6), (7a) and (7b), and the epidemic population game), Section I-C (the orderings, Definition 1 and the Main Problem), Section III (the payoff mechanism (12a) and (12b)), Section III-A (Theorem 1, Proposition 1, Remarks 2 and 3, and Corollary 1), Section III-B (anytime bound), Section III-C (learning the choice function) and Appendices B (Lemma 2 and the proof of Theorem 1, Parts 1–3) and C (the proof of Proposition 1), <https://doi.org/10.48550/arXiv.2401.15475>.
