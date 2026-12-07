# Basic reproduction number of a hepatitis B model with vaccination and carriers

This page concerns a discrete-time hepatitis B model with vaccination, vertical transmission and chronic carriers, written with a variable-order Caputo difference operator. It asks for the basic reproduction number of the model, computed by the next-generation method at the disease-free state.

**Model.** The population is divided into susceptible $S$, acutely infected $A$, latent/immune-phase $M$, chronic carriers $C$, recovered $R$ and vaccinated $V$ individuals. For a sequence $u$ and an order $0<\alpha(t)<1$, the variable-order Caputo difference operator is

$$\Delta^{\alpha(t)}u(t)=\frac{1}{\Gamma(1-\alpha(t))}\sum_{s=0}^{t-(1-\alpha(t))}(t-\sigma(s))^{(-\alpha(t))}\,\Delta u(s),$$

where $\Gamma$ is the gamma function, $\sigma(s)=s+1$, $\Delta u(s)=u(s+1)-u(s)$ is the forward difference and $x^{(p)}=\Gamma(x+1)/\Gamma(x-p+1)$ is the discrete factorial function (the operator is the ordinary difference or derivative when $\alpha\equiv1$). The model is

$$\begin{aligned}
\Delta^{\alpha(t)}S&=\delta d(1-rC)+wV-(\mu_1+\beta M+n\beta C+k)S,\\
\Delta^{\alpha(t)}A&=(\beta M+n\beta C)S-(\mu_1+\gamma)A,\\
\Delta^{\alpha(t)}M&=\gamma A+(\delta dr-\mu_1-\mu_2-a-m)M,\\
\Delta^{\alpha(t)}C&=aM-(e+\mu_1)C,\\
\Delta^{\alpha(t)}R&=mM+eC-\mu_1R,\\
\Delta^{\alpha(t)}V&=\delta(1-d)+kS-(\mu_1+w)V.
\end{aligned}$$

Here $\delta$ is recruitment, $d$ the rate of births without successful vaccination and $r$ the infected rate of mothers, a vertical-transmission coefficient that multiplies the carrier class $C$ in the recruitment of $S$ and the latent class $M$ in the $M$ equation. $k$ is the vaccination rate, $w$ the waning rate of vaccine immunity, $\beta$ the transmission coefficient, $n$ the relative infectiousness of carriers, $\gamma$ the rate at which acutely infected individuals pass to $M$, $a$ and $m$ the rates at which $M$ individuals pass to $C$ and to $R$, $e$ the recovery rate of carriers, $\mu_1$ natural and $\mu_2$ disease-induced mortality. All parameters are positive.

**Next-generation matrices.** At the disease-free state the susceptible level is $S_0=\delta(w+d\mu_1)/\big(\mu_1(w+k+\mu_1)\big)$ and $A=M=C=R=0$. In the infected classes, ordered $(A,M,C,R)$, the matrix $\mathbf F$ of new infections has first row $(0,\beta S_0,n\beta S_0,0)$ and zeros elsewhere, and the matrix of the other transitions is

$$\mathbf V=\begin{pmatrix}\mu_1+\gamma&0&0&0\\-\gamma&\mu_1+\mu_2+a+m-\delta dr&0&0\\0&-a&e+\mu_1&0\\0&-m&-e&\mu_1\end{pmatrix}.$$

The basic reproduction number $\mathcal R_0$ is the spectral radius $\rho(\mathbf F\mathbf V^{-1})$.

**Theorem.** Assume $\mu_1+\mu_2+a+m > r\delta d$, so that the $M$ stage has a positive net exit rate. By the next-generation method, the basic reproduction number is

$$\mathcal R_0=\frac{\delta\beta\gamma(\mu_1+e+na)(w+d\mu_1)}{\mu_1(\mu_1+\gamma)(\mu_1+e)(w+k+\mu_1)(\mu_1+\mu_2+a+m-r\delta d)}.$$

## Remarks

The page claims no stability of the disease-free equilibrium: the stability region of the fractional difference operator is bounded, so the source's eigenvalue-argument condition (its Theorem 2.1, used in its Theorem 4.1) does not give stability, and the eigenvalue $-(\mu_1+k+w)$ of the Jacobian at the disease-free state can lie outside that region while $\mathcal R_0<1$.

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof depends on

- [Basic reproduction number of the next-generation matrix](../../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Proof sketch

At the disease-free state the susceptible level is $S_0=\delta(w+d\mu_1)/\big(\mu_1(w+k+\mu_1)\big)$: vaccination at rate $k$ removes susceptibles, and waning at rate $w$ returns them. A new infection passes through the acute class with probability $\gamma/(\mu_1+\gamma)$. In the $M$ stage it infects at rate $\beta S_0$ for a mean time $1/(\mu_1+\mu_2+a+m-r\delta d)$; vertical transmission lengthens this effective time. Without the hypothesis $\mu_1+\mu_2+a+m>r\delta d$ the $M$-diagonal entry of the Jacobian at the disease-free state is nonnegative, the denominator of $\mathcal R_0$ is not positive, and $M$ can grow even though the formula gives $\mathcal R_0<1$. With probability proportional to $a$ it moves on to the chronic stage, where it infects with relative strength $n$ for mean time $1/(\mu_1+e)$. Multiplying these factors gives $\mathcal R_0=\rho(\mathbf F\mathbf V^{-1})$. No stability claim is drawn from $\mathcal R_0<1$: the rows of the Jacobian at the disease-free state for $A$, $M$, $C$ and $R$ do not involve $S$ or $V$, so $-\mu_1$ and $-(\mu_1+k+w)$ are eigenvalues whatever $\beta$ is, and for large $k+w$ the second lies outside the bounded stability region of the fractional difference operator, while $\mathcal R_0$, proportional to $\beta$, is below $1$ for small $\beta$. Raising $k$ or lowering $w$ reduces $\mathcal R_0$ through $S_0$.

## Sources

- Meriem Boukhobza, Amar Debbouche, Lingeshwaran Shangerganesh and Delfim F.M. Torres, "Modeling the dynamics of the Hepatitis B virus via a variable-order discrete system", *Chaos, Solitons & Fractals* 184 (2024), 114987, <https://doi.org/10.1016/j.chaos.2024.114987>. Preprint version: arXiv:2405.14887 (2024), Section 4, <https://doi.org/10.48550/arXiv.2405.14887>.
