# Levins model with time-varying colonization and extinction

**Setting.** The fraction $p(t)$ of occupied habitat patches satisfies the nonautonomous Levins equation

$$p' = c(t)\,p(1-p) - e(t)\,p,$$

where the colonization rate $c$ and extinction rate $e$ are bounded, continuous and positive functions on $[0,\infty)$, with $c(t)\ge c_*>0$. Let $\mathcal{D}(t) = e(t)-c(t)$ and $\Phi(t,s) = \exp\!\big(\int_s^t\mathcal{D}(r)\,dr\big)$, the transition function of the scalar linear equation $x' = \mathcal{D}(t)x$.

**Definition.** For $\lambda \in \mathbb{R}$, the shifted equation $x' = (\mathcal{D}(t)-\lambda)x$ has an **exponential dichotomy** on $[0,\infty)$ if there are $K \ge 1$ and $\alpha > 0$ with $\Phi(t,s)e^{-\lambda(t-s)} \le Ke^{-\alpha(t-s)}$ for all $0 \le s \le t$, or there are $L \ge 1$ and $\eta > 0$ with $\Phi(\tau,s)e^{-\lambda(\tau-s)} \le Le^{-\eta(s-\tau)}$ for all $0 \le \tau \le s$. The **exponential dichotomy spectrum** $\Sigma(\mathcal{D})$ is the set of the $\lambda \in \mathbb{R}$ for which the shifted equation has no exponential dichotomy on $[0,\infty)$.

## Remarks

The source's claims beyond the statement above. The preprint describes the spectrum using the lower and upper Bohl exponents (Appendix A, Proposition 1) and treats persistence and extinction in the cases inside and outside that spectrum (Appendix A, Theorem 1; Appendix B, Theorem 2). Section 4.1 explains the reduction to the classical Levins results for positive constant rates.

## Sources

- G. Robledo and R. Bustamante, "Generalizing the Levins metapopulation model to time varying colonization and extinction rates", arXiv:2504.20396v1 (2025), Section 2.2 ((2.4) and (2.5)), Section 3.1 ((3.4), (3.5), (3.8) and (3.9)), Section 4.1, Appendix A (Definitions 1 and 2, Proposition 1, Theorem 1) and Appendix B (Theorem 2), <https://arxiv.org/abs/2504.20396v1>.
- R. Bustamante and G. Robledo, "Generalizing the Levins metapopulation model onto time varying colonization and extinction rates", *Journal of Mathematical Biology* 93(6) (2026), 67, <https://doi.org/10.1007/s00285-026-02485-0>: Appendix A, Definitions 4 and 5 and (A.2)–(A.4), for the definition (read on the publisher's article page, where this appendix is public; the published version writes $\mathcal{D} = c - e$ and uses the coefficient $-\mathcal{D}$; the rest of the published article was not read).
