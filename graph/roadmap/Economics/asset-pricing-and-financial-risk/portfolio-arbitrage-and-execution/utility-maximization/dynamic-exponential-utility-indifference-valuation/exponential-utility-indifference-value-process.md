# Exponential utility indifference value process

Let $S$ be a locally bounded $\mathbb R^d$-valued semimartingale on $(\Omega, \mathcal F, (\mathcal F_t)_{0 \le t \le T}, P)$ under the usual conditions, the discounted prices of $d$ risky assets. Let $\mathcal P^e$ be the set of probability measures $Q \approx P$ under which $S$ is a local martingale, and assume that $\mathcal P^{e,f} = \{Q \in \mathcal P^e : H(Q|P) < \infty\}$ is nonempty, where $H$ is relative entropy. $Z^Q$ is the density process of $Q$ with respect to $P$ and $Z^Q_{t,T} = Z^Q_T/Z^Q_t$.

- $\Theta$ is the set of predictable $S$-integrable $\vartheta$ for which $G(\vartheta) = \int \vartheta\,dS$ is a $Q$-martingale for every $Q \in \mathcal P^{e,f}$, and $G_{t,T}(\vartheta) = \int_t^T \vartheta\,dS$.
- For $\alpha \in (0, \infty)$ and a claim $B \in L^\infty(\mathcal F_T)$, the dynamic value of selling $B$ at time $t$ with initial capital $x_t$ is

    $$V^B_t(x_t) = \operatorname*{ess\,sup}_{\vartheta \in \Theta} E\big[-e^{-\alpha(x_t + G_{t,T}(\vartheta) - B)} \,\big|\, \mathcal F_t\big],$$

    and the *exponential utility indifference value* $C_t(B; \alpha)$ is the $\mathcal F_t$-measurable random variable with $V^0_t(x_t) = V^B_t(x_t + C_t(B; \alpha))$; it does not depend on $x_t$.

- $Q^E = \operatorname{argmin}_{Q \in \mathcal P^{e,f}} H(Q|P)$ is the *minimal entropy martingale measure*, with density process $Z^E$.
- The *superreplication price process* is

    $$C^*_t(B) = \operatorname{ess\,sup}_{Q \in \mathcal P^e} E_Q[B \mid \mathcal F_t].$$

## Sources

- M. Mania and M. Schweizer, "Dynamic exponential utility indifference valuation", *The Annals of Applied Probability* 15(3):2113–2143, 2005, <https://doi.org/10.1214/105051605000000395>, read from the IMS electronic reprint arXiv:math/0508489v1, which differs from the original only in pagination and typographic detail: Section 1, (1.1)–(1.3), the standing assumptions on $S$, $\mathcal P^e$, $\mathcal P^{e,f}$, $\Theta$ and $B$, and the definition of $Q^E$; Section 6.2, the definition of $C^*$.
