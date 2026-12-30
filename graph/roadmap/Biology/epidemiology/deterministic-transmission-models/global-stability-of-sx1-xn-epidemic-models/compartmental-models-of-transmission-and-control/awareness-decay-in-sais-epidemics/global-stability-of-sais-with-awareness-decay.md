# Global stability of SAIS with awareness decay

What happens in the long run to an SAIS epidemic on a regular random network when aware individuals lose their awareness at a constant positive rate, however slow? This page describes the equilibria of the mean-field model with awareness decay and their global stability.

**Model.** On a $k$-regular random network, where every node has exactly $k$ neighbours chosen at random, individuals are susceptible, aware or infectious. The fractions of these individuals are $s$, $a$ and $i=1-s-a$. Infectious individuals recover at rate $\delta$. Susceptibles are infected at per-node rate $\beta$, and they become aware at rate $\kappa$, through contact with infectious neighbours. Aware individuals are infected at the reduced rate $\beta_a<\beta$ and lose awareness at rate $\delta_a>0$. Here $\beta,\kappa,\beta_a$ are per-node rates, $k$ times the per-contact rates. Throughout, $\beta,\beta_a,\kappa,\delta,\delta_a>0$ with $\beta_a<\beta$. The mean-field system on regular random networks is

$$\dot s=(1-s-a)\bigl(\delta-(\kappa+\beta)s\bigr)+\delta_aa,\qquad \dot a=(1-s-a)(\kappa s-\beta_aa)-\delta_aa,$$

on the triangle $R=\{s,a\ge0,\ s+a\le1\}$. The edge $L=\{s+a=1\}$ of $R$ consists of disease-free states. Without awareness decay ($\delta_a=0$), every point of $L$ is an equilibrium, so the disease-free equilibria form a continuum. The fully susceptible state $(1,0)$ is the disease-free equilibrium. An interior equilibrium is an equilibrium in the interior of $R$.

**Theorem.** With awareness decay, $\delta_a>0$, the continuum of disease-free equilibria on $L$ collapses to the single disease-free equilibrium $(1,0)$. If $\delta<\beta$, there is a unique interior equilibrium, which is globally asymptotically stable; if $\delta>\beta$, the disease-free equilibrium is the only equilibrium and is globally asymptotically stable. The threshold is the classical $\beta=\delta$, independent of the awareness parameters, however small $\delta_a$ is.

## Remarks

**The source’s claims beyond the statement above.** Awareness decay drives every disease-free state back to fully susceptible, where invasion is governed by $\beta$ versus $\delta$ alone, and the bifurcation becomes the standard transcritical one of the SIS model (Juher, Kiss and Saldaña, Sections 2–5, mean-field system and Theorem 5.7).
## Sources

- David Juher, Istvan Z. Kiss and Joan Saldana, "Analysis of an epidemic model with awareness decay on regular random networks", arXiv:1406.3075 (2014), Sections 2–5 (mean-field system), Section 5, Theorem 5.7, <https://doi.org/10.48550/arXiv.1406.3075>.
