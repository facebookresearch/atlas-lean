# Transitions inside the gPS localized phase

This page is about the localized phase $h>0$ of the generalized Poland–Scheraga (gPS) model for two strands with length ratio $\gamma$. It asks at which values of the contact reward $h$ the free energy is analytic, and how smooth it stays, away from the denaturation point.

**Model.** Two DNA strands of lengths $N$ and $M$ (not necessarily equal or complementary) are paired at the points of a bivariate renewal process $\tau=\{\tau_0=(0,0),\tau_1,\tau_2,\dots\}\subset\mathbb N_0^2$ with both coordinates strictly increasing. The inter-arrival law is

$$\mathbf P(\tau_1=(n,m))=K(n+m),\qquad K(n)=\frac{L(n)}{n^{1+\alpha}},\quad n\ge2,$$

with $L$ slowly varying (that is, $L(cn)/L(n)\to1$ as $n\to\infty$ for every $c>0$), $\alpha\ge1$ and $\sum_{n,m\ge1}K(n+m)=1$. Each contact is rewarded by $e^{h}$, $h\in\mathbb R$, so the constrained partition function is

$$Z^c_{N,M,h}=\sum_{n=1}^{N\wedge M}\ \sum_{\substack{l\in\mathbb N^n\\|l|=N}}\ \sum_{\substack{t\in\mathbb N^n\\|t|=M}}\ \prod_{i=1}^ne^{h}K(l_i+t_i),$$

where $N\wedge M=\min(N,M)$ and $|l|=l_1+\dots+l_n$. The free version $Z^f_{N,M,h}=\sum_{i\le N,j\le M}K_f(i)K_f(j)Z^c_{N-i,M-j,h}$ allows unbound end segments with weights $K_f(n)=\overline L(n)/n^{\overline\alpha}$ for $n\ge1$, where $\overline L$ is slowly varying and $\overline\alpha\in\mathbb R$, and $K_f(0)=1$. The free energy is $\mathrm F_\gamma(h)=\lim\frac1N\log Z^f_{N,M,h}$ as $N,M\to\infty$ with $M/N\to\gamma$, and it coincides with the constrained limit. $\mathrm F'_\gamma$ is the derivative of $h\mapsto\mathrm F_\gamma(h)$.

**Critical asymmetry.** For $h>0$ let $g(h)>0$ be the unique solution of $\sum_{n,m\ge1}K(n+m)e^{h-(n+m)g}=1$, and let $\xi\in\mathbb N^2$ be a random vector with $\mathbf P(\xi=(n,m))=\tilde K_h(n,m):=e^{h-(n+m)g(h)}K(n+m)$, the inter-arrival law of the tilted renewal $\tilde\tau_h$. Set $\Lambda(\theta)=\sup_{\lambda\in\mathbb R^2}\{\langle\lambda,\theta\rangle-\log\mathbf E[e^{\langle\lambda,\xi\rangle}]\}$ and $D_h(\theta)=\inf_{s>0}\Lambda(s\theta)/s$ for $\theta\in\mathbb R^2$. There is $\gamma_c(h)>1$ such that $\gamma\mapsto D_h(1,\gamma)$ is strictly convex on the Cramér interval $(1/\gamma_c(h),\gamma_c(h))$ and affine for $\gamma>\gamma_c(h)$ and for $\gamma<1/\gamma_c(h)$. In words, $\gamma_c(h)$ is the critical asymmetry beyond which the strand-length mismatch can no longer be absorbed by typical loops.

**Theorem.** Let $\alpha\ge1$ and $\gamma\ge1$. For fixed $\gamma$, $\mathrm F_\gamma$ is analytic at every $h>0$ where $\gamma_c(h)\ne\gamma$, and fails to be analytic where $\gamma_c(h)-\gamma$ changes sign. The derivative $\mathrm F'_\gamma$ remains continuous on $(0,\infty)$.

## Expansion

Inside the localized phase, when the imposed aspect ratio $\gamma$ leaves the range of typical renewal directions, the excess length condenses into one macroscopic loop. This produces extra critical points that earlier physics analyses captured only partially.

## Sources

- Giambattista Giacomin, Maha Khatib, "Generalized Poland-Scheraga denaturation model and two-dimensional renewal processes", arXiv:1510.07996 (2015), Theorem 1.5, <https://doi.org/10.48550/arXiv.1510.07996>.
