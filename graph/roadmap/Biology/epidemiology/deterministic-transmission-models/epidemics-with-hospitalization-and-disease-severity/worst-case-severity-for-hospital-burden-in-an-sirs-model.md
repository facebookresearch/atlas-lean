# Worst-case severity for hospital burden in an SIRS model

**Model.** With population fractions $S,I,C,H,R$ (susceptible, standard course, critical course awaiting hospitalization, hospitalized, recovered),

$$\dot S=-\beta S(I+C)+\varepsilon R,\quad \dot I=(1-\theta)\beta S(I+C)-\gamma_II,\quad \dot C=\theta\beta S(I+C)-\gamma_CC,$$

$$\dot H=\gamma_CC-\gamma_HH,\qquad \dot R=\gamma_II+\gamma_HH-\varepsilon R,$$

where $\theta\in[0,1]$ is the probability of a severe course, hospitalized individuals do not transmit, and immunity wanes slowly, $0<\varepsilon\ll\beta,\gamma_I,\gamma_C,\gamma_H$.

**Thresholds.** The basic reproduction number is

$$\mathcal R_0(\theta)=\beta\Big(\frac{1-\theta}{\gamma_I}+\frac{\theta}{\gamma_C}\Big),$$

nonincreasing in $\theta$ when $\gamma_I\le\gamma_C$. If $\gamma_I<\beta<\gamma_C$, a positive endemic equilibrium exists exactly for $\theta<\theta^*=\frac{1/\gamma_I-1/\beta}{1/\gamma_I-1/\gamma_C}\in(0,1)$.

**Theorem (worst-case severity).** For $k>0$, compare the endemic cost rates $kH$ for $\mathcal R_0(\theta)>1$ to leading order in $\varepsilon$, not the exact costs over a finite time interval. The leading term is proportional to $f(\theta)=\theta\,(1-1/\mathcal R_0(\theta))$, with a positive factor independent of $\theta$. Then, for $\gamma_I<\gamma_C$, $\tilde\theta=1$ if $\beta\ge\gamma_C^2/\gamma_I$, while if $\beta<\gamma_C^2/\gamma_I$ (and $\beta>\gamma_I$) the maximizer is

$$\tilde\theta=\frac{\gamma_C}{\gamma_C-\gamma_I}\Big(1-\sqrt{\frac{\gamma_I}{\beta}}\Big)<1,$$

which lies in $(0,\theta^*)$ when $\gamma_I<\beta<\gamma_C$. If $\gamma_I=\gamma_C=\gamma$, then $\mathcal R_0=\beta/\gamma$, and $\tilde\theta=1$ when $\beta>\gamma_C$. If $\gamma_I>\gamma_C$, then $\mathcal R_0$ increases with $\theta$ and $\tilde\theta=1$ when $\beta>\gamma_C$. In both cases there is no positive endemic equilibrium for any severity if $\beta\le\gamma_C$.

## Expansion

With $a=\beta/\gamma_I$ and $b=\beta/\gamma_C$, $\mathcal R_0=a-(a-b)\theta$ and $f'(\theta)=1-a/\mathcal R_0^2$, so for $a>b$ and $a>1$ an interior critical point must satisfy $\mathcal R_0(\tilde\theta)=\sqrt a$, giving $\tilde\theta=(a-\sqrt a)/(a-b)$, which equals the stated formula and is below $1$ iff $b<\sqrt a$, i.e. $\beta<\gamma_C^2/\gamma_I$. The slow waning rate $\varepsilon$ makes the system two-timescale. For $\gamma_I=\gamma_C$, the $\varepsilon=0$ fast system with $S(0)>0$ and $I(0)+C(0)>0$ has the constant of motion $\log S-\mathcal R_0(S+I+C)$ and gives final sizes $S_\infty\in(0,1/\mathcal R_0)$. With slow waning, fast waves can alternate with replenishment of susceptibles. The analysis uses geometric singular perturbation theory and includes a delayed loss of stability. Simulations of the first wave show that its cost-maximizing severity is close to the equilibrium value $\tilde\theta$. The same model describes partial self-quarantine of symptomatic cases.

## Sources

- J. Borsotti, "An SIRS model with hospitalizations: economic impact by disease severity", *Chaos, Solitons & Fractals* 200 (2025), 116951, Section 2 (model, Proposition 1), Section 3 (Proposition 2, Lemma 1, Theorems 1-2, Proposition 3), Section 4 (Propositions 4-5, Lemma 2) and Section 5 (endemic-equilibrium analysis of $f(\theta)$, formulas for $\theta^*$ and $\tilde\theta$), <https://doi.org/10.1016/j.chaos.2025.116951> (preprint arXiv:2503.03540).
