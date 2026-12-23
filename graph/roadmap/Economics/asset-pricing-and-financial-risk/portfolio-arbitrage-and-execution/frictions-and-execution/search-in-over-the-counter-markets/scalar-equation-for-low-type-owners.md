# Scalar equation for the mass of low-type owners

Fix $0<s<1$ and $\lambda,\rho,\lambda_u,\lambda_d>0$ in the [investor-type mass dynamics](investor-type-mass-dynamics.md). For real $w,z$ put

$$
\begin{aligned}
B(w)&=\lambda_u+\lambda_d+\rho+2\lambda(1-s-w),\\
C(w)&=\lambda_d s+\rho\max\{0,s+w-1\},\\
G(w,z)&=C(w)-B(w)z-2\lambda z^2.
\end{aligned}
$$

Let $w:[0,\infty)\to[0,1]$ follow the [low-type mass equation](low-type-investor-mass.md) $\dot w=\lambda_d-(\lambda_u+\lambda_d)w$. For a real function $x$ on the same half-line set

$$
(\mu_{ho},\mu_{hn},\mu_{lo},\mu_{ln})=(s-x,1-s-w+x,x,w-x).
$$

These four functions solve the mass dynamics if and only if, for all $t\ge 0$,

$$
\max\{0,s+w(t)-1\}\le x(t)\le\min\{s,w(t)\},\qquad
\dot x(t)=G(w(t),x(t)).
$$

Derivatives at zero are from the right. Every solution has this form with $w=\mu_{lo}+\mu_{ln}$ and $x=\mu_{lo}$. All four masses lie strictly between zero and one at every $t>0$, even if some vanish initially.

## Depends on

- [Investor-type masses in an over-the-counter market with search](investor-type-mass-dynamics.md)
- [Exponential convergence of the low-type investor mass](low-type-investor-mass.md)

## Proof depends on

- [Fermat's theorem at a local minimum](../../../../../Analysis/real-functions/differential-calculus/local-extrema-and-the-second-derivative-test/fermat-s-theorem-at-a-local-minimum.md)

## Sources

- ATLAS, `library/Domains/Economics/Finance/OverTheCounterSearch.lean`, `InvestorType` and `IsInvestorTypeMasses` (lines 32–36 and 86–96), for the coordinates and definition of a solution only. The scalar characterization and strict interior bounds are derived here.
