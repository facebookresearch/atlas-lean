# Reproduction number of a hepatitis B model with vaccination and chronic carriers

**Model.** The population is divided into susceptible $S$, acutely infected $A$, latent/immune-phase $M$, chronic carriers $C$, recovered $R$ and vaccinated $V$ individuals. With a variable-order Caputo difference operator $\Delta^{\alpha(t)}$, $0<\alpha(t)<1$ (the ordinary difference or derivative when $\alpha\equiv1$),

$$\begin{aligned}
\Delta^{\alpha(t)}S&=\delta d(1-rC)+wV-(\mu_1+\beta M+n\beta C+k)S,\\
\Delta^{\alpha(t)}A&=(\beta M+n\beta C)S-(\mu_1+\gamma)A,\\
\Delta^{\alpha(t)}M&=\gamma A+(\delta dr-\mu_1-\mu_2-a-m)M,\\
\Delta^{\alpha(t)}C&=aM-(e+\mu_1)C,\\
\Delta^{\alpha(t)}R&=mM+eC-\mu_1R,\\
\Delta^{\alpha(t)}V&=\delta(1-d)+kS-(\mu_1+w)V.
\end{aligned}$$

Here $\delta$ is recruitment, $d$ the rate of births without successful vaccination and $r$ the infected rate of mothers (the source's Table 1 glosses $r$ as the infected rate of mothers with acute HB virus; in the model it multiplies the carrier class $C$ in the recruitment of $S$ and the latent class $M$ in the $M$ equation), $k$ the vaccination rate, $w$ the waning rate of vaccine immunity, $n$ the relative infectiousness of carriers, $\mu_1$ natural and $\mu_2$ disease-induced mortality.

**Theorem.** If each right-hand side is Lipschitz in its own unknown, with constants $m_1, \dots, m_6$ (the source's Lemma 3.1, which holds the other unknowns fixed), and $\kappa m_i/\Gamma(\alpha(t)) < 1$ for $i = 1, \dots, 6$, with $\kappa$ the constant that the source's Theorem 3.1 writes as $k$ without defining it, then the system has a unique solution on $[0,T]$. Assume $\mu_1+\mu_2+a+m > r\delta d$, so that the $M$ stage has a positive net exit rate. By the next-generation method, the basic reproduction number is

$$\mathcal R_0=\frac{\delta\beta\gamma(\mu_1+e+na)(w+d\mu_1)}{\mu_1(\mu_1+\gamma)(\mu_1+e)(w+k+\mu_1)(\mu_1+\mu_2+a+m-r\delta d)},$$

The page claims no stability of the disease-free equilibrium: the stability region of the fractional difference operator is bounded, so the source's eigenvalue-argument condition (its Theorem 2.1, used in its Theorem 4.1) does not give stability, and the eigenvalue $-(\mu_1+k+w)$ of the Jacobian at the disease-free state can lie outside that region while $\mathcal R_0<1$. The total population $B=S+A+M+C+R+V$ satisfies $\Delta^{\alpha(t)}B=\delta-\mu_1B-\mu_2M+\delta dr(M-C)$, so it obeys no bound $B<\delta/\mu_1$ in general: a bound of this kind needs $B(0)<\delta/\mu_1$ together with control of the vertical-transmission term $\delta drM$. This corrects Theorem 3.3 of the source and its proof, which print $\Delta^{\alpha(t)}B(t)=\delta-\mu_{1}B-\mu_{2}M$ and conclude $0<S(t)+A(t)+M(t)+C(t)+R(t)+V(t)<\delta/\mu_{1}$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof sketch

At the disease-free state the susceptible level is $S_0=\delta(w+d\mu_1)/\big(\mu_1(w+k+\mu_1)\big)$: vaccination at rate $k$ removes susceptibles, and waning at rate $w$ returns them. A new infection passes through the acute class with probability $\gamma/(\mu_1+\gamma)$. In the $M$ stage it infects at rate $\beta S_0$ for a mean time $1/(\mu_1+\mu_2+a+m-r\delta d)$; vertical transmission lengthens this effective time. Without the hypothesis $\mu_1+\mu_2+a+m>r\delta d$ the $M$-diagonal entry of the Jacobian at the disease-free state is nonnegative, the denominator of $\mathcal R_0$ is not positive, and $M$ can grow even though the formula gives $\mathcal R_0<1$. With probability proportional to $a$ it moves on to the chronic stage, where it infects with relative strength $n$ for mean time $1/(\mu_1+e)$. Multiplying these factors gives $\mathcal R_0=\rho(FV^{-1})$. No stability claim is drawn from $\mathcal R_0<1$: the rows of the Jacobian at the disease-free state for $A$, $M$, $C$ and $R$ do not involve $S$ or $V$, so $-\mu_1$ and $-(\mu_1+k+w)$ are eigenvalues whatever $\beta$ is, and for large $k+w$ the second lies outside the bounded stability region of the fractional difference operator, while $\mathcal R_0$, proportional to $\beta$, is below $1$ for small $\beta$. Raising $k$ or lowering $w$ reduces $\mathcal R_0$ through $S_0$.

The page claims no positivity. The source's Theorem 3.2 states that solutions starting in $\mathbb R_+^6$ remain there, but its proof only checks the signs of the right-hand sides on the boundary of $\mathbb R_+^6$, a continuous-time argument. For the difference operator the first step is $S(t_1) = S(0) + c\,f_S(0)$ with $c > 0$, and with $S(0) = 1$, $M(0) = K/\beta$ and the other classes $0$ one has $f_S(0) = \delta d - \mu_1 - k - K$, so $S(t_1) < 0$ once $K > \delta d + 1/c$.

## Sources

- Meriem Boukhobza, Amar Debbouche, Lingeshwaran Shangerganesh and Delfim F.M. Torres, "Modeling the dynamics of the Hepatitis B virus via a variable-order discrete system", *Chaos, Solitons & Fractals* 184 (2024), 114987, <https://doi.org/10.1016/j.chaos.2024.114987>. Preprint version: arXiv:2405.14887 (2024), Section 1 (model), Theorem 3.1 (existence and uniqueness), Theorem 3.2 (positivity, not established for the difference operator and not used here), Theorem 3.3 (bound on the total population, corrected above), Section 4 ($\mathcal R_0$ by the next-generation matrix; its Theorem 4.1, local stability of the disease-free equilibrium, is not used here), <https://doi.org/10.48550/arXiv.2405.14887>.
