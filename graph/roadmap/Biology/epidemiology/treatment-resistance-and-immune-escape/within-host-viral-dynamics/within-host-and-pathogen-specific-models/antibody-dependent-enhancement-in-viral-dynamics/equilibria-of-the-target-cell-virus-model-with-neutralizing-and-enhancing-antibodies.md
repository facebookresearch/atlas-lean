# Equilibria of the target-cell virus model with neutralizing and enhancing antibodies

Extend the basic within-host virus model with target cells $T$, infected cells $I$, free virus $V$ and antibodies $A$:

$$
\dot T=\Lambda-\mu T-\beta(A)VT,\quad \dot I=\beta(A)VT-\delta I,\quad \dot V=\omega I-cV-bAV,\quad \dot A=aVA-\sigma A,\quad \beta(A)=\beta_0+\beta_1A,
$$

with all real parameters other than $\beta_1$ positive and $\delta>\mu$ (infected cells die faster than target cells; the source's Assumption 1, used in its stability analysis). Here $b$ is the average neutralizing power of antibodies, small for weakly neutralizing ones, and $\beta_1\ge0$ measures antibody-dependent enhancement (ADE) of infection.

Equilibria are nonnegative states at which all four rates vanish. Stability means Lyapunov stability: for every $\varepsilon>0$ there is $r>0$ such that on every interval $[0,s]$ with $s>0$, each solution starting at a nonnegative state within $r$ of the equilibrium stays within $\varepsilon$ of it, in the maximum norm. Unstable means not stable.

Let

$$
R_0=\frac{\beta_0\omega\Lambda}{c\delta\mu},\qquad V^{is}=(R_0-1)\frac{\mu}{\beta_0},\qquad V^t=\frac\sigma a,
$$

and assume $V^{is}>V^t$, which implies $R_0>1$.

1. The infection-free equilibrium $(\Lambda/\mu,0,0,0)$ is unstable.
2. The antibody-free (immunosuppression) equilibrium has $V=V^{is}$, $I=(R_0-1)\frac{c\mu}{\omega\beta_0}$ and $T=\frac{\delta c}{\omega\beta_0}$, and is unstable.
3. There is a unique immune-controlled equilibrium ($A>0$). It has $V=V^t=\sigma/a$. Its antibody level $A^f$ is the unique positive root of

    $$
    \omega\beta(A)\Lambda=\delta(c+bA)\big(\mu+\beta(A)V^t\big),
    $$

    and $T^f=\frac{\delta(c+bA^f)}{\omega\beta(A^f)}$, $I^f=\frac{(c+bA^f)V^t}{\omega}$.
4. Without ADE ($\beta_1=0$) this is the unique stable equilibrium, with $T=\frac{\Lambda}{\mu+\beta_0V^t}$, $I=\frac{\beta_0\Lambda V^t}{\delta(\mu+\beta_0V^t)}$ and $A=\frac{c\,\beta_0(V^{is}-V^t)}{b(\mu+\beta_0V^t)}$.

## Sources

The formulas for $T$ in item 2 and $A$ in item 4 are corrections made here to the expressions printed in the preprint (Proposition 2, item 2, and Proposition 1, equation (10), respectively) (not read; unverified).

- Antoine Danchin, Oriane Pagani-Azizi, Gabriel Turinici and Ghozlane Yahiaoui, "COVID-19 Adaptive Humoral Immunity Models: Weakly Neutralizing Versus Antibody-Disease Enhancement Scenarios", *Acta Biotheoretica* 70 (2022), 23, <https://doi.org/10.1007/s10441-022-09447-1>. Preprint version: arXiv:2207.03222 (2022), model (eq:fullmodelT)–(eq:fullmodelbeta), Assumptions 1–2 and definition (eq:defR0) (Section 3), Propositions 1–2, the stability analysis in the appendix (with $\zeta=\delta-\mu>0$), <https://doi.org/10.48550/arXiv.2207.03222>.
