# Global dynamics of SAIS without awareness decay

What happens in the long run to an epidemic in which contact with infectious neighbours makes susceptible individuals aware and less susceptible, and aware individuals never forget? This page describes the global behaviour of the mean-field SAIS model on regular random networks when awareness does not decay.

**Model.** On a $k$-regular random network, where every node has exactly $k$ neighbours chosen at random, individuals are susceptible, aware or infectious. The fractions of these individuals are $s$, $a$ and $i=1-s-a$. Infectious individuals recover at rate $\delta$. Susceptibles are infected at per-node rate $\beta$, and they become aware at rate $\kappa$, through contact with infectious neighbours. Aware individuals are infected at the reduced rate $\beta_a<\beta$ and never lose awareness. Here $\beta,\kappa,\beta_a$ are per-node rates, $k$ times the per-contact rates. Throughout, $\beta,\beta_a,\kappa,\delta>0$ with $\beta_a<\beta$. The mean-field system on regular random networks is

$$\dot s=(1-s-a)\bigl(\delta-(\kappa+\beta)s\bigr),\qquad \dot a=(1-s-a)(\kappa s-\beta_aa),$$

on the triangle $R=\{s,a\ge0,\ s+a\le1\}$. The edge $L=\{s+a=1\}$ of $R$ consists of disease-free states $(s,1-s)$, $0\le s\le1$, and each of them is an equilibrium. A trajectory inside $R$ is one starting at $(s(0),a(0))\in R$ with $s(0)+a(0)<1$, that is, with a positive initial fraction of infectious individuals. An endemic equilibrium is an equilibrium of $R$ off $L$, where $i>0$.

**Theorem.** (1) If $\beta\le\delta$, every trajectory inside $R$ ends at a point of $L$, with $s+a$ increasing to $1$. (2) If $\beta_a<\delta<\beta$, the point $s_0^*=\frac{\delta-\beta_a}{\beta-\beta_a}$ splits $L$ into a continuum of unstable equilibria ($s>s_0^*$) and a continuum of locally stable ones ($s<s_0^*$), with the threshold equilibrium $(s_0^*,1-s_0^*)$ between them. If $\kappa\ge\kappa^*=\frac{\beta_a(\beta-\delta)}{\delta-\beta_a}$, every trajectory inside $R$ ends at a point $(s,1-s)$ of $L$ with $s\le s_0^*$. If $\kappa<\kappa^*$, an endemic equilibrium $\bigl(\frac{\delta}{\kappa+\beta},\frac{\kappa\delta}{\beta_a(\kappa+\beta)}\bigr)$ bifurcates from $(s_0^*,1-s_0^*)$ at $\kappa=\kappa^*$ and attracts the trajectories inside $R$ with initial value $a(0)<1-s_0^*$. (3) If $\delta<\beta_a<\beta$, the endemic equilibrium $\bigl(\frac{\delta}{\kappa+\beta},\frac{\kappa\delta}{\beta_a(\kappa+\beta)}\bigr)$ is globally asymptotically stable on $R\setminus L$: it attracts every trajectory inside $R$.

## Remarks

**The source’s claims beyond the statement above.** Without decay there is a second, die-out threshold $\kappa^*$ with slow extinction along a line of equilibria. Without decay, any mixture of susceptible and aware individuals with no infection is an equilibrium. The disease-free set is therefore a line, and the stability of each of its points depends on the fraction of aware individuals through the condition $\beta s+\beta_a a<\delta$ (Juher, Kiss and Saldaña, Sections 2–5, mean-field system and Theorem 4.2).
## Sources

- David Juher, Istvan Z. Kiss and Joan Saldana, "Analysis of an epidemic model with awareness decay on regular random networks", arXiv:1406.3075 (2014), Sections 2–5 (mean-field system), Section 4, Theorem 4.2, <https://doi.org/10.48550/arXiv.1406.3075>.
