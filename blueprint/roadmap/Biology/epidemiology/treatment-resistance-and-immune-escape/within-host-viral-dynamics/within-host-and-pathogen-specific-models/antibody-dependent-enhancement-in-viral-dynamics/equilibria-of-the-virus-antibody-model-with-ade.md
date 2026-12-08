# Equilibria of the virus-antibody model with ADE

This page describes the equilibria of a within-host model of target cells, infected cells, free virus and antibodies. In this model, antibodies neutralize the virus and may also enhance infection (antibody-dependent enhancement, ADE). It asks which equilibria the model has and which of them are unstable.

Extend the basic within-host virus model with target cells $T$, infected cells $I$, free virus $V$ and antibodies $A$:

$$
\dot T=\Lambda-\mu T-\beta(A)VT,\quad \dot I=\beta(A)VT-\delta I,\quad \dot V=\omega I-cV-bAV,\quad \dot A=aVA-\sigma A,\quad \beta(A)=\beta_0+\beta_1A,
$$

with all constants positive and $\delta>\mu$ (infected cells die faster than target cells). Here $\Lambda$ is the production rate of target cells and $\mu$ is their death rate. $\beta_0$ is the rate at which free virus infects target cells. $\delta$ is the death rate of infected cells, and $\omega$ is the rate at which infected cells produce virus. $c$ is the clearance rate of free virus. $a$ is the rate at which free virus stimulates antibody production, and $\sigma$ is the decay rate of antibodies. $b$ is the average neutralizing power of antibodies, small for weakly neutralizing ones, and $\beta_1\ge0$ measures antibody-dependent enhancement (ADE) of infection. Let

$$
R_0=\frac{\beta_0\omega\Lambda}{c\delta\mu},\qquad V^{is}=(R_0-1)\frac{\mu}{\beta_0},\qquad V^t=\frac\sigma a,
$$

and assume $V^{is}>V^t$, which implies $R_0>1$.

**Proposition.** Under these assumptions, the infection-free equilibrium $(\Lambda/\mu,0,0,0)$ is unstable. The antibody-free (immunosuppression) equilibrium has $V=V^{is}$, $I=(R_0-1)\frac{c\mu}{\omega\beta_0}$ and $T=\frac{\delta c}{\omega\beta_0}$, and is unstable. At the immune-controlled equilibrium the antibody equation forces the virus load to $V=V^t=\sigma/a$. The antibody level $A^f$ is the unique positive root of
$$
\omega\beta(A)\Lambda=\delta(c+bA)\big(\mu+\beta(A)V^t\big),
$$
and $T^f=\frac{\delta(c+bA^f)}{\omega\beta(A^f)}$, $I^f=\frac{(c+bA^f)V^t}{\omega}$.

## Proof sketch

The antibody equation gives $A=0$ or $V=\sigma/a$. On $A=0$ the system is the standard target-cell model, with its immunosuppression equilibrium at $V^{is}$. Because $V^{is}>V^t$, the antibody direction is unstable there. On $V=V^t$, the $T$ and $I$ equations give $T$ and $I$ in terms of $A$, and the $V$ equation becomes the quadratic for $A$. The source prints the antibody-free $T$ with $\mu$ in place of $\omega$ (Proposition 2, item 2). The formulas above follow directly from the equilibrium equations.

## Sources

- Antoine Danchin, Oriane Pagani-Azizi, Gabriel Turinici and Ghozlane Yahiaoui, "COVID-19 Adaptive Humoral Immunity Models: Weakly Neutralizing Versus Antibody-Disease Enhancement Scenarios", *Acta Biotheoretica* 70 (2022), 23, <https://doi.org/10.1007/s10441-022-09447-1>. Preprint version: arXiv:2207.03222 (2022), Proposition 2, items 1–3 (Section 3), <https://doi.org/10.48550/arXiv.2207.03222>.
