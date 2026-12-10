# Thinning yields an inhomogeneous Poisson process

This page is about thinning (Lewis–Shedler). It asks which counting process you get when a Poisson random measure on the time–mark plane keeps only its atoms under the graph of a bounded function $\Lambda$, and you then count those atoms in time. It is the basis of the exact simulation of individual-based population models.

**Setting and notation.** Fix a time horizon $T > 0$. A Poisson random measure $\bar Q = \sum_{\ell \ge 1} \delta_{(\bar T_\ell, \bar\Theta_\ell)}$ on $[0,T]\times\mathbb R_+$ is a random counting measure. Each of its atoms $(\bar T_\ell, \bar\Theta_\ell)$ is made of a candidate time $\bar T_\ell$ and a mark $\bar\Theta_\ell$, and $\delta_y$ is the unit mass at $y$. Lebesgue intensity means that the mean number of atoms in a set equals the area of that set. The dominating rate $\bar\Lambda$ is a constant, and $\Lambda : [0,T] \to \mathbb R_+$ is the target intensity. $\mathbf 1_{\{A\}}$ is the indicator of the event $A$. An inhomogeneous Poisson process with intensity $\Lambda$ is a counting process with independent increments, whose number of jumps in $[s,t]$ is Poisson with mean $\int_s^t \Lambda(u)\,du$.

**Proposition.** Let $\bar Q$ be a Poisson random measure on $[0,T]\times\mathbb R_+$ with Lebesgue intensity and atoms $(\bar T_\ell, \bar\Theta_\ell)$, and let $\Lambda$ be a non-negative function with $\Lambda \le \bar\Lambda$. Then

$$N^\Lambda_t = \sum_{\ell \ge 1} \mathbf 1_{\{\bar T_\ell \le t\}}\, \mathbf 1_{\{\bar\Theta_\ell \le \Lambda(\bar T_\ell)\}}$$

is an inhomogeneous Poisson process with intensity $\Lambda$. Equivalently, candidate event times are generated at the dominating rate $\bar\Lambda$ and each is accepted with probability $\Lambda(\bar T_\ell)/\bar\Lambda$.

## Proof sketch

Thinning (Lewis–Shedler) follows from the mapping and restriction theorems for Poisson random measures: restricting $\bar Q$ to the region under the graph of $\Lambda$ gives a Poisson measure whose time projection has intensity $\Lambda(t)\,dt$.

## Sources

- Daphné Giorgi, Sarah Kaakai and Vincent Lemaire, "Efficient simulation of individual-based population models", *Computo* (2024), <https://doi.org/10.57750/sfxn-1t05>. Preprint version: arXiv:2303.06183 (2023), Proposition PropThinning (Section "Population simulation"), <https://doi.org/10.48550/arXiv.2303.06183>.
