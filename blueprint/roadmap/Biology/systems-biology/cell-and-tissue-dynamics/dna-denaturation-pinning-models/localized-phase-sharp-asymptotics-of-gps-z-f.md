# Localized-phase sharp asymptotics of gPS Z^f

This page is about the free partition function of the generalized Poland–Scheraga (gPS) model for two strands of lengths $N$ and $M\sim\gamma N$ in the localized phase $h>0$. It asks for its exact asymptotic size, beyond the exponential rate, when the length ratio lies in the Cramér interval.

**Model.** Two DNA strands of lengths $N$ and $M$ (not necessarily equal or complementary) are paired at the points of a bivariate renewal process $\tau=\{\tau_0=(0,0),\tau_1,\tau_2,\dots\}\subset\mathbb N_0^2$ with both coordinates strictly increasing. The inter-arrival law is

$$\mathbf P(\tau_1=(n,m))=K(n+m),\qquad K(n)=\frac{L(n)}{n^{1+\alpha}},\quad n\ge2,$$

with $L$ slowly varying (that is, $L(cn)/L(n)\to1$ as $n\to\infty$ for every $c>0$), $\alpha\ge1$ and $\sum_{n,m\ge1}K(n+m)=1$. Each contact is rewarded by $e^{h}$, $h\in\mathbb R$, so the constrained partition function is

$$Z^c_{N,M,h}=\sum_{n=1}^{N\wedge M}\ \sum_{\substack{l\in\mathbb N^n\\|l|=N}}\ \sum_{\substack{t\in\mathbb N^n\\|t|=M}}\ \prod_{i=1}^ne^{h}K(l_i+t_i),$$

where $N\wedge M=\min(N,M)$ and $|l|=l_1+\dots+l_n$. The free version $Z^f_{N,M,h}=\sum_{i\le N,j\le M}K_f(i)K_f(j)Z^c_{N-i,M-j,h}$ allows unbound end segments with weights $K_f(n)=\overline L(n)/n^{\overline\alpha}$ for $n\ge1$, where $\overline L$ is slowly varying and $\overline\alpha\in\mathbb R$, and $K_f(0)=1$. For $\gamma>0$ the free energy is $\mathrm F_\gamma(h)=\lim\frac1N\log Z^f_{N,M,h}$ as $N,M\to\infty$ with $M/N\to\gamma$, and it coincides with the constrained limit. $\mathrm F_{M/N}(h)$ is this function at $\gamma=M/N$.

**Critical asymmetry.** For $h>0$ let $g(h)>0$ be the unique solution of $\sum_{n,m\ge1}K(n+m)e^{h-(n+m)g}=1$, and let $\xi\in\mathbb N^2$ be a random vector with $\mathbf P(\xi=(n,m))=\tilde K_h(n,m):=e^{h-(n+m)g(h)}K(n+m)$, the inter-arrival law of the tilted renewal $\tilde\tau_h$. Set $\Lambda(\theta)=\sup_{\lambda\in\mathbb R^2}\{\langle\lambda,\theta\rangle-\log\mathbf E[e^{\langle\lambda,\xi\rangle}]\}$ and $D_h(\theta)=\inf_{s>0}\Lambda(s\theta)/s$ for $\theta\in\mathbb R^2$. There is $\gamma_c(h)>1$ such that $\gamma\mapsto D_h(1,\gamma)$ is strictly convex on the Cramér interval $(1/\gamma_c(h),\gamma_c(h))$ and affine for $\gamma>\gamma_c(h)$ and for $\gamma<1/\gamma_c(h)$. In words, $\gamma_c(h)$ is the critical asymmetry beyond which the strand-length mismatch can no longer be absorbed by typical loops.

**Notation.** $M\sim\gamma N$ means $N,M\to\infty$ with $M/N\to\gamma$, and $a_N\sim b_N$ means $a_N/b_N\to1$ in this limit. $c_{\gamma,h}$ is a positive constant that depends on $\gamma$ and $h$ (and on $K$ and $K_f$) but not on $N$ and $M$.

**Theorem.** Let $\alpha>1$. For $h>0$ and $\gamma\in(1/\gamma_c(h),\gamma_c(h))$, $Z^f_{N,M,h}\sim c_{\gamma,h}N^{-1/2}\exp(N\mathrm F_{M/N}(h))$ as $M\sim\gamma N$.

## Expansion

Writing the partition function through the bivariate renewal makes the model exactly solvable. Local limit theorems for bivariate renewals give the $N^{-1/2}$ prefactor.

## Sources

- Giambattista Giacomin, Maha Khatib, "Generalized Poland-Scheraga denaturation model and two-dimensional renewal processes", arXiv:1510.07996 (2015), Theorem 1.6, part (1), <https://doi.org/10.48550/arXiv.1510.07996>.
