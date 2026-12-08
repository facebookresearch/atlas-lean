# Stable virus-antibody equilibrium without ADE

This page concerns a within-host model of target cells, infected cells, free virus and antibodies in the case without antibody-dependent enhancement (ADE), so antibodies only neutralize the virus. It asks which equilibrium of this model is stable and what its values are.

Extend the basic within-host virus model with target cells $T$, infected cells $I$, free virus $V$ and antibodies $A$:

$$
\dot T=\Lambda-\mu T-\beta(A)VT,\quad \dot I=\beta(A)VT-\delta I,\quad \dot V=\omega I-cV-bAV,\quad \dot A=aVA-\sigma A,\quad \beta(A)=\beta_0+\beta_1A,
$$

with all constants positive and $\delta>\mu$ (infected cells die faster than target cells). Here $\Lambda$ is the production rate of target cells and $\mu$ is their death rate. $\beta_0$ is the rate at which free virus infects target cells. $\delta$ is the death rate of infected cells, and $\omega$ is the rate at which infected cells produce virus. $c$ is the clearance rate of free virus. $a$ is the rate at which free virus stimulates antibody production, and $\sigma$ is the decay rate of antibodies. $b$ is the average neutralizing power of antibodies, small for weakly neutralizing ones, and $\beta_1\ge0$ measures antibody-dependent enhancement (ADE) of infection. Without ADE, $\beta_1=0$ and $\beta(A)=\beta_0$. Let

$$
R_0=\frac{\beta_0\omega\Lambda}{c\delta\mu},\qquad V^{is}=(R_0-1)\frac{\mu}{\beta_0},\qquad V^t=\frac\sigma a,
$$

and assume $V^{is}>V^t$, which implies $R_0>1$.

**Proposition.** Under these assumptions, consider the immune-controlled equilibrium, the equilibrium with antibodies present, at which the antibody equation forces the virus load to $V=V^t=\sigma/a$. Without ADE ($\beta_1=0$) this is the unique stable equilibrium, with $V=V^t$, $T=\frac{\Lambda}{\mu+\beta_0V^t}$, $I=\frac{\beta_0\Lambda V^t}{\delta(\mu+\beta_0V^t)}$ and $A=\frac{c\,\beta_0(V^{is}-V^t)}{b(\mu+\beta_0V^t)}$.

**Note on the source.** This proposition is Proposition 1 of the source with one correction. The source prints the antibody level as $\frac{c(V^{is}-V^t)}{\beta_0 b(\mu+\beta_0V^t)}$, so it divides by $\beta_0$ where the value above multiplies by it. This appears to be a typo, because the printed value does not make the virus equation zero at equilibrium. The source's values of $T$, $I$ and $V$ agree with the values above.

## Proof sketch

On $V=V^t$, the $T$ and $I$ equations give $T=\frac{\Lambda}{\mu+\beta_0V^t}$ and $I=\frac{\beta_0\Lambda V^t}{\delta(\mu+\beta_0V^t)}$. With $\beta_1=0$, setting the virus equation to zero gives $\omega I=(c+bA)V^t$, which is linear in $A$. So $c+bA=\frac{\omega\beta_0\Lambda}{\delta(\mu+\beta_0V^t)}$. Because $\omega\beta_0\Lambda=R_0c\delta\mu$, this gives $bA=\frac{c\,(R_0\mu-\mu-\beta_0V^t)}{\mu+\beta_0V^t}=\frac{c\,\beta_0(V^{is}-V^t)}{\mu+\beta_0V^t}$. This is the antibody level above, and it is positive because $V^{is}>V^t$. The source proves stability with the Routh–Hurwitz criterion.

## Sources

- Antoine Danchin, Oriane Pagani-Azizi, Gabriel Turinici and Ghozlane Yahiaoui, "COVID-19 Adaptive Humoral Immunity Models: Weakly Neutralizing Versus Antibody-Disease Enhancement Scenarios", *Acta Biotheoretica* 70 (2022), 23, <https://doi.org/10.1007/s10441-022-09447-1>. Preprint version: arXiv:2207.03222 (2022), Proposition 1 (Section 3), <https://doi.org/10.48550/arXiv.2207.03222>.
