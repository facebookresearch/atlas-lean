# Competitive exclusion in a two-strain SIR model

In an exponentially growing population, two strains of one disease compete for the same susceptibles under vaccination, and no individual carries both strains. In the density-scaled model, this page asks which strain survives in the long run, as a function of the strains' contact rates and removal rates.

**Model.** A population grows exponentially at net rate $\lambda-\mu$ (births $\lambda N$, deaths $\mu$ per capita, no disease mortality). Here $S$ counts susceptible individuals, $I_i$ counts individuals infected with strain $i$, and $R$ counts removed (recovered, immune or quarantined) individuals. $N=S+I_1+I_2+R$ is the whole population, of initial size $N_0$. Two strains with contact rates $\beta_1,\beta_2$ and removal rates $\gamma_1,\gamma_2$ compete for susceptibles without coinfection, and susceptibles are vaccinated at rate $\omega$:

$$
\begin{aligned}
\dot S&=\lambda N-\beta_1S\tfrac{I_1}{N}-\beta_2S\tfrac{I_2}{N}-(\omega+\mu)S,\qquad
\dot I_i=\beta_iS\tfrac{I_i}{N}-(\gamma_i+\mu)I_i\ (i=1,2),\\
\dot R&=\gamma_1I_1+\gamma_2I_2+\omega S-\mu R,\qquad N(t)=N_0e^{(\lambda-\mu)t}.
\end{aligned}
$$

In proportions $x=S/N$, $y=I_1/N$, $z=I_2/N$ the mortality cancels and

$$
\dot x=\lambda(1-x)-\omega x-\beta_1xy-\beta_2xz,\qquad \dot y=y\,\psi_1(x),\qquad \dot z=z\,\psi_2(x),\qquad \psi_i(x)=\beta_ix-\gamma_i-\lambda,
$$

on the compact invariant simplex $x+y+z\le1$, $x>0$, $y,z\ge0$.

**Theorem.** *(Competitive exclusion.)* If $\gamma_2>\gamma_1$ and $\beta_2-\beta_1<\gamma_2-\gamma_1$, then $z(t)\to0$ for every solution with $y(0)>0$: strain 1 outcompetes strain 2, whether the dynamics are stationary or oscillatory.

## Expansion

The ratio of the two infected classes satisfies $\frac{d}{dt}\frac yz=\frac yz\big(\psi_1(x)-\psi_2(x)\big)=\frac yz\big((\beta_1-\beta_2)x+\gamma_2-\gamma_1\big)$. The bracket is affine in $x$ and positive at $x=0$ and $x=1$ under the hypotheses, hence positive on $[0,1]$; so $y/z$ increases without bound along every solution and, since proportions are bounded, $z\to0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Torsten Lindström, "On the stochastic engine of transmittable diseases in exponentially growing populations", arXiv:2104.03254 (2021), Theorem 1 (competitive exclusion), <https://doi.org/10.48550/arXiv.2104.03254>.
