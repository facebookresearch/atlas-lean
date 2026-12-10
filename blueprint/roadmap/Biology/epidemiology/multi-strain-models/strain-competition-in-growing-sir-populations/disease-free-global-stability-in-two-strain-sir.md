# Disease-free global stability in two-strain SIR

This page uses the density-scaled two-strain SIR model of an exponentially growing, vaccinated population. It concerns the state with no infected individuals, and asks when every solution approaches that state. The answer is given in terms of each strain's susceptible threshold.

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

on the compact invariant simplex $x+y+z\le1$, $x>0$, $y,z\ge0$. For each strain let $x_i=(\gamma_i+\lambda)/\beta_i$ be its susceptible threshold, the value of $x$ at which $\psi_i$ vanishes.

**Theorem.** The disease-free state $(\lambda/(\lambda+\omega),0,0)$ always exists, and is globally asymptotically stable if $x_1,x_2\ge\lambda/(\lambda+\omega)$.

## Depends on

None.

## Proof depends on

- [LaSalle's invariance principle](../../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Sources

- Torsten Lindström, "On the stochastic engine of transmittable diseases in exponentially growing populations", arXiv:2104.03254 (2021), Section 3, the paragraph before Theorem 2 (equilibria and disease-free global stability), <https://doi.org/10.48550/arXiv.2104.03254>.
