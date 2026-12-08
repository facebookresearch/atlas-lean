# Bellman-consistent distribution-shift coefficient

The Bellman-consistent distribution-shift coefficient $\mathscr C(\nu;\mu,\mathcal F,\pi)$ measures how much the squared Bellman error of a policy $\pi$ can grow, over a value-function class $\mathcal F$, when the state-action distribution changes from the data distribution $\mu$ to $\nu$.

**Setting.** A decision process has finite state and action sets $S$ and $A$, real rewards $R(s,a)$, real transition values $P(s'\mid s,a)$ for $s,s'\in S$ and $a\in A$, and a real discount $\gamma$. For a stochastic policy $\pi:S\to\Delta(A)$ and $f:S\times A\to\mathbb R$ write $f(s',\pi)=\mathbb E_{a'\sim\pi(\cdot\mid s')}[f(s',a')]$, and let the [policy Bellman operator](../../../mdp-policy-gradient-and-td-learning/temporal-difference-learning/return-based-off-policy-learning/q-function-bellman-operator.md) be

$$
(\mathcal T^\pi f)(s,a)=R(s,a)+\gamma\sum_{s'\in S}P(s'\mid s,a)\,f(s',\pi).
$$

For a distribution $\nu$ on $S\times A$, $\|f\|_{2,\nu}^2=\mathbb E_{(s,a)\sim\nu}[f(s,a)^2]=\sum_{(s,a)}\nu(s,a)\,f(s,a)^2$. A class $\mathcal F$ of functions $S\times A\to\mathbb R$ is given, and $\mu$ is a distribution on $S\times A$.

**Definition (Xie, Cheng, Jiang, Mineiro and Agarwal, Definition 1).** For a distribution $\nu$ on $S\times A$, the class $\mathcal F$ and a policy $\pi$,

$$
\mathscr C(\nu;\mu,\mathcal F,\pi)=\sup_{f\in\mathcal F}\frac{\|f-\mathcal T^\pi f\|_{2,\nu}^2}{\|f-\mathcal T^\pi f\|_{2,\mu}^2}\in[0,\infty],
$$

where a ratio $u/0$ is $0$ when $u=0$ and $+\infty$ when $u>0$, and the supremum over the empty class is $0$.

## Remarks

Xie et al.'s setting (Section 2) is an MDP $(S,A,P,R,\gamma,s_0)$ with transitions $P:S\times A\to\Delta(S)$, a reward function $R:S\times A\to[0,R_{\max}]$, a discount $\gamma\in[0,1)$ and a deterministic initial state $s_0$, with $V_{\max}=R_{\max}/(1-\gamma)$, a value-function class $\mathcal F$ of functions into $[0,V_{\max}]$ and the data distribution $\mu$ on $S\times A$; the definition above contains it as a special case.

Xie et al. (Section 2, Definition 1) write a maximum over $\mathcal F$, which they take finite in their general results, and give no convention for a vanishing denominator. They leave $\mathcal F$ nonempty implicit: their maximum needs it, and their realizability assumption (Assumption 1, Section 2) gives, for every policy of their policy class, a function in $\mathcal F$ that approximates its action value. In their setting (Section 2) the action value $Q^\pi$ is the unique fixed point of $\mathcal T^\pi$; see [the action value as the fixed point of the Q-function Bellman operator](../../../mdp-policy-gradient-and-td-learning/temporal-difference-learning/return-based-off-policy-learning/q-function-bellman-operator-fixed-point.md).

They introduce the coefficient as generalizing "prior definitions specific to linear function approximation", citing Agarwal, Kakade, Lee and Mahajan and Duan, Jia and Wang, and remark after Definition 1 (Section 2):

- "Intuitively, $\mathscr C(\nu;\mu,\mathcal F,\pi)$ measures how well Bellman errors under $\pi$ transfer between the distributions $\nu$ and $\mu$. For instance, a small value of $\mathscr C(d_\pi;\mu,\mathcal F,\pi)$ enables accurate policy evaluation for $\pi$ using data collected under $\mu$", with $d_\pi$ the normalized discounted state-action occupancy of $\pi$ from $s_0$.
- $\mathscr C(\nu;\mu,\mathcal F,\pi)\le\|\nu/\mu\|_\infty=\sup_{s,a}\nu(s,a)/\mu(s,a)$ for every $\pi$ and $\mathcal F$, and the coefficient can be tighter: "two distributions $\nu$ and $\mu$ that are sufficiently disparate might admit a reasonable transfer, so long as this difference is not detected by $\pi$ and $\mathcal F$".
- In linear MDPs, boundedness of $\mathscr C$ for all admissible $\nu$ "can be implied from the standard coverage assumption for linear MDPs that considers the spectrum of the feature covariance matrix under $\mu$; see Section 3.1". Section 3.1 of arXiv v6 (Definition 2) takes the class linear in the features, $\mathcal F_\Phi=\{\phi(\cdot,\cdot)^{\mathsf T}\theta:\theta\in\mathbb R^d,\ \|\theta\|_2\le L_1,\ \phi(\cdot,\cdot)^{\mathsf T}\theta\in[0,V_{\max}]\}$ for a feature map $\phi$ with $\|\phi(s,a)\|_2\le1$, where the conference version's Definition 2 has no bound on $\|\theta\|_2$; the remark in Section 2 leaves this class implicit. For a general class it fails, see the Expansion.

## Expansion

The following is derived here, not stated in the source. The supremum and the reading of $u/0$ are not the source's: they make the coefficient well defined for an infinite class, for the empty class and for a vanishing denominator, and for a finite nonempty class the supremum is the source's maximum.

The bound by $\|\nu/\mu\|_\infty$ is termwise: $\|g\|_{2,\nu}^2=\sum_{(s,a)}g(s,a)^2\nu(s,a)\le\|\nu/\mu\|_\infty\sum_{(s,a)}g(s,a)^2\mu(s,a)$ for $g=f-\mathcal T^\pi f$, and the supremum over $f$ keeps the bound.

The linear-MDP remark needs the linear class. Take two states $s_1,s_2$, one action, reward $0$ with $R_{\max}=1$, every transition probability $1/2$ and $\gamma=1/2$: this is a linear MDP with the constant feature $\phi\equiv1$, and the feature covariance under every $\mu$ is $1$. The function $f$ with $f(s_1)=1/3$ and $f(s_2)=1$ maps into $[0,V_{\max}]=[0,2]$, and $\mathcal T^\pi f\equiv1/3$, so $f-\mathcal T^\pi f$ is $0$ at $s_1$ and $2/3$ at $s_2$. With $\mu$ the point mass at $s_1$ and $s_0=s_1$, $d_\pi$ puts mass $1/4$ on $s_2$, so $\|f-\mathcal T^\pi f\|_{2,d_\pi}^2=1/9$ while $\|f-\mathcal T^\pi f\|_{2,\mu}^2=0$, and $\mathscr C(d_\pi;\mu,\{f\},\pi)=\infty$.

## Sources

- T. Xie, C.-A. Cheng, N. Jiang, P. Mineiro and A. Agarwal, *Bellman-consistent Pessimism for Offline Reinforcement Learning*, Advances in Neural Information Processing Systems 34 (NeurIPS 2021), pp. 6683–6694. [arXiv:2106.06926v6](https://arxiv.org/abs/2106.06926v6), §2 (the setting, Assumption 1, Definition 1 and the remarks after it) and §3.1 (Definition 2, whose bound $\|\theta\|_2\le L_1$ on the linear class is arXiv v6's); the numbering matches the [conference version](https://proceedings.neurips.cc/paper/2021/file/34f98c7c5d7063181da890ea8d25265a-Paper.pdf).
