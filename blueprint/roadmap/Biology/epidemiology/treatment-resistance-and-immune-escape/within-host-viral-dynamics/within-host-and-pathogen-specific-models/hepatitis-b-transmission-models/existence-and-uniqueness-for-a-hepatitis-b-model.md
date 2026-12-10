# Existence and uniqueness for a hepatitis B model with vaccination and carriers

This page concerns a discrete-time hepatitis B model with vaccination, vertical transmission and chronic carriers, written with a variable-order Caputo difference operator. It asks under which conditions the model has exactly one solution on a finite time interval.

**Model.** The population is divided into susceptible $S$, acutely infected $A$, latent/immune-phase $M$, chronic carriers $C$, recovered $R$ and vaccinated $V$ individuals, at the times $t=0,1,\dots,T$ of a finite horizon $T$. For a sequence $u$ and an order $0<\alpha(t)<1$, the variable-order Caputo difference operator is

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

Here $\delta$ is recruitment, $d$ the rate of births without successful vaccination and $r$ the infected rate of mothers, a vertical-transmission coefficient that multiplies the carrier class $C$ in the recruitment of $S$ and the latent class $M$ in the $M$ equation. $k$ is the vaccination rate, $w$ the waning rate of vaccine immunity, $\beta$ the transmission coefficient, $n$ the relative infectiousness of carriers, $\gamma$ the rate at which acutely infected individuals pass to $M$, $a$ and $m$ the rates at which $M$ individuals pass to $C$ and to $R$, $e$ the recovery rate of carriers, $\mu_1$ natural and $\mu_2$ disease-induced mortality. All parameters are positive, and the initial values $S(0),\dots,V(0)$ are given.

**Constants.** Write $L_1,\dots,L_6$ for the right-hand sides of the equations for $S,A,M,C,R,V$. The constant $m_i$ (distinct from the rate $m$) is a Lipschitz constant of $L_i$ in its own unknown when the other unknowns are held fixed, for example $\|L_1(S)-L_1(S^*)\|\le m_1\|S-S^*\|$ with $m_1=\|\mu_1+\beta M+n\beta C+k\|$. The system is solved through the variable-order fractional sum $\Delta^{-\alpha(t)}u(t)=\frac{1}{\Gamma(\alpha(t))}\sum_{s=0}^{t-\alpha(t)}(t-\sigma(s))^{(\alpha(t)-1)}u(s)$, and $\kappa>0$ is a constant that bounds its kernel sum: $\sum_{s=0}^{t-\alpha(t)}(t-\sigma(s))^{(\alpha(t)-1)}\le\kappa$ for all $t$ in $[0,T]$.

**Theorem.** If each right-hand side is Lipschitz in its own unknown, with constants $m_1, \dots, m_6$, and $\kappa m_i/\Gamma(\alpha(t)) < 1$ for $i = 1, \dots, 6$, then the system has a unique solution on $[0,T]$.

## Remarks

The total population $B=S+A+M+C+R+V$ satisfies $\Delta^{\alpha(t)}B=\delta-\mu_1B-\mu_2M+\delta dr(M-C)$, so it obeys no bound $B<\delta/\mu_1$ in general: a bound of this kind needs $B(0)<\delta/\mu_1$ together with control of the vertical-transmission term $\delta drM$. This corrects Theorem 3.3 of the source and its proof, which print $\Delta^{\alpha(t)}B(t)=\delta-\mu_{1}B-\mu_{2}M$ and conclude $0<S(t)+A(t)+M(t)+C(t)+R(t)+V(t)<\delta/\mu_{1}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Meriem Boukhobza, Amar Debbouche, Lingeshwaran Shangerganesh and Delfim F.M. Torres, "Modeling the dynamics of the Hepatitis B virus via a variable-order discrete system", *Chaos, Solitons & Fractals* 184 (2024), 114987, <https://doi.org/10.1016/j.chaos.2024.114987>. Preprint version: arXiv:2405.14887 (2024), Theorem 3.1, <https://doi.org/10.48550/arXiv.2405.14887>.
