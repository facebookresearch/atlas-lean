# Endemic global stability in two-strain SIR

This page uses the density-scaled two-strain SIR model of an exponentially growing, vaccinated population. It concerns the endemic state in which only one strain is present. It asks from which initial proportions the solutions approach that state, as a function of the strains' susceptible thresholds.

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

on the compact invariant simplex $x+y+z\le1$, $x>0$, $y,z\ge0$. For each strain let $x_i=(\gamma_i+\lambda)/\beta_i$ be its susceptible threshold, the value of $x$ at which $\psi_i$ vanishes. Let $F_1(x)=\frac{\lambda(1-x)-\omega x}{\beta_1x}$, so that, when $z=0$, $\dot x=0$ exactly on the curve $y=F_1(x)$. The positive octant is $x,y,z>0$, and the positive $xy$-plane is $z=0$, $x,y>0$.

**Theorem.** If $x_1<\min\{x_2,\lambda/(\lambda+\omega)\}$, the endemic equilibrium $(x_1,F_1(x_1),0)$ is globally asymptotically stable in the positive octant and in the positive $xy$-plane; symmetrically for strain 2.

Consequently, evolution selects the strain with the smallest susceptible threshold $x_i=(\gamma_i+\lambda)/\beta_i$, i.e. it maximizes the ability to raise the *proportion* of infected individuals, as long as stochastic oscillations keep $x$ near its deterministic equilibrium.

## Expansion

Global stability of the strain-1 endemic state uses the Lyapunov function $W=x_2\Big(\int_{x_1}^{x}\frac{\psi_1(s)}{\beta_1s}ds+\int_{F_1(x_1)}^{y}\frac{s-F_1(x_1)}{s}ds\Big)+x_1z$, whose derivative is $x_2\psi_1(x)\big(F_1(x)-F_1(x_1)\big)+\beta_2x\,z\,(x_1-x_2)\le0$ because $F_1$ is decreasing and $x_1<x_2$; LaSalle's principle concludes. The density threshold involves the birth rate $\lambda$ rather than $\mu$, so $R_0$ (which counts infected numbers) is not the threshold for proportions. With realistic parameters ($\lambda,\mu$ tiny compared with $\beta,\gamma$) the endemic proportion of infected is very small, so the deterministic prediction is carried by few individuals; the stochastic counterpart then shows large oscillations and extinction, more violently in small isolated populations.

## Depends on

None.

## Proof depends on

- [LaSalle's invariance principle](../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Sources

- Torsten Lindström, "On the stochastic engine of transmittable diseases in exponentially growing populations", arXiv:2104.03254 (2021), Theorem 2 and Remark 1 (global stability), <https://doi.org/10.48550/arXiv.2104.03254>.
