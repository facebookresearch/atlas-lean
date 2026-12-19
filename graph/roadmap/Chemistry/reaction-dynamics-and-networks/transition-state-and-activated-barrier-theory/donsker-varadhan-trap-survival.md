# Donsker–Varadhan Stretched-Exponential Trap Survival

For Brownian motion among Poisson-distributed absorbing traps in $\mathbb{R}^d$, the trap-averaged survival probability decays as $\exp\bigl(-k(\nu,d)\,t^{d/(d+2)}\bigr)$ at long times, with an explicit constant set by the trap density and the principal Dirichlet eigenvalue of a ball.

Let $d\ge 1$, let $W$ be a standard Brownian motion in $\mathbb{R}^d$ (generator $\tfrac12\Delta$) started at the origin, and for $a>0$ let the Wiener sausage be $W^a(t)=\bigcup_{0\le s\le t}\overline{B}(W(s),a)$, with $|\cdot|$ denoting Lebesgue measure. Let $\omega$ be a Poisson point process in $\mathbb{R}^d$ of intensity $\nu>0$, independent of $W$, and place an absorbing closed ball of radius $a$ at each point of $\omega$. The annealed survival probability is

$$
S(t)=\mathbb{E}_{\omega}\,\mathbb{P}_W\bigl(W(s)\notin\textstyle\bigcup_{y\in\omega}\overline{B}(y,a)\ \text{for all}\ 0\le s\le t\bigr)=\mathbb{E}\bigl[e^{-\nu|W^a(t)|}\bigr].
$$

Let $\lambda_d>0$ be the principal Dirichlet eigenvalue of $-\tfrac12\Delta$ on the ball of unit volume in $\mathbb{R}^d$.

Theorem. For every $a>0$ and $\nu>0$,

$$
\lim_{t\to\infty}t^{-d/(d+2)}\log S(t)=-k(\nu,d),\qquad k(\nu,d)=\nu^{2/(d+2)}\,\frac{d+2}{2}\,\Bigl(\frac{2\lambda_d}{d}\Bigr)^{d/(d+2)} .
$$

The limit does not depend on the trap radius $a$. For a diffusing particle with generator $D\Delta$ the same statement holds with $t$ replaced by $2Dt$. In particular $S(t)$ decays more slowly than any exponential, so the stretched-exponential law eventually dominates the exponential decay predicted by mean-field Smoluchowski rate theory.

## Context

The Donsker–Varadhan law is the rigorous long-time asymptotics of diffusion-limited trapping and fluorescence quenching in random media: survival is dominated by rare large trap-free regions, an effect missed by rate-constant kinetics. The optimal-ball variational principle behind it is a prototype of large-deviation reasoning in chemical kinetics.

## Depends on

None.

## Proof depends on

None.

## Expansion

The Poisson void probability gives $S(t)=\mathbb{E}\,e^{-\nu|W^a(t)|}$. The lower bound forces the path to stay in a ball of volume $V$ for time $t$, at probability cost $e^{-\lambda_dV^{-2/d}t(1+o(1))}$, while the sausage volume is then at most about $V$; optimizing $\nu V+\lambda_dV^{-2/d}t$ over $V$ gives $V^{\ast}=(2\lambda_dt/(d\nu))^{d/(d+2)}$ and the value $k(\nu,d)\,t^{d/(d+2)}$. The matching upper bound is the hard part: Donsker and Varadhan prove a large-deviation principle for the occupation measure of Brownian motion on a large torus, express $\mathbb{E}\,e^{-\nu|W^a(t)|}$ through a variational problem over densities, and solve it by the Faber–Krahn inequality, which shows that balls minimize the principal Dirichlet eigenvalue at fixed volume. Prerequisites are the Poisson void probability, the Dirichlet eigenvalue of the ball and Brownian confinement estimates, the Donsker–Varadhan large-deviation principle for occupation measures, and the Faber–Krahn inequality.

## Sources

- M. D. Donsker and S. R. S. Varadhan, Asymptotics for the Wiener sausage, Comm. Pure Appl. Math. 28 (1975) 525–565. [doi:10.1002/cpa.3160280406](https://doi.org/10.1002/cpa.3160280406)
