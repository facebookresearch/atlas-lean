# Pointwise error of the UCRL-VTR+ clipped variance estimate

Fix a stage $h\in\{1,\ldots,H\}$ in an episodic linear mixture MDP of horizon $H\ge 1$ and feature dimension $d\ge 1$, with countable nonempty state space $\mathcal S$ and finite nonempty action space $\mathcal A$. Write $P_h(\cdot\mid s,a)$ for the stage transition law and $\theta_h^\star\in\mathbb R^d$ for its parameter. At a state–action pair $(s,a)$, let $v:\mathcal S\to[0,H]$, $x=\phi_v(s,a)$ and $z=\phi_{v^2}(s,a)$, where $\phi_f(s,a)=\sum_{s'\in\mathcal S}\phi(s'\mid s,a)f(s')$ and the square of a function is pointwise. Let $\hat\theta,\tilde\theta\in\mathbb R^d$ denote the first- and second-moment parameter estimates and let $\hat\Sigma,\tilde\Sigma$ be their symmetric positive definite Gram matrices. The bound is pointwise in these inputs. For $b\ge 0$ put $[u]_b=\min\{b,\max\{0,u\}\}$, and set $\bar v=[\langle z,\tilde\theta\rangle]_{H^2}-[\langle x,\hat\theta\rangle]_H^2$. If $S'\sim P_h(\cdot\mid s,a)$ and $\|w\|_M=\sqrt{w^{\mathsf T}Mw}$, then

$$
\begin{aligned}
\big|\bar v-\operatorname{Var}(v(S'))\big|
&\le \min\{H^2,\ \|z\|_{\tilde\Sigma^{-1}}\|\tilde\theta-\theta_h^\star\|_{\tilde\Sigma}\} \\
&\quad+\min\{H^2,\ 2H\|x\|_{\hat\Sigma^{-1}}\|\hat\theta-\theta_h^\star\|_{\hat\Sigma}\}.
\end{aligned}
$$

## Depends on

- [Linear mixture MDP](linear-mixture-mdp.md)

## Proof depends on

- [One-step moments in a linear mixture MDP](../linear-mixture-moments.md)

## Sources

- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", Conference on Learning Theory (COLT 2021), PMLR 134:4532–4576, arXiv:2012.08507v2, Appendix C.1, Lemma C.1 and equations (C.1)–(C.3).
