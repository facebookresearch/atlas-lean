# Delocalized-phase sharp asymptotics of gPS Z^f

This page is about the free partition function of the generalized Poland–Scheraga (gPS) model for two strands of lengths $N$ and $M\sim\gamma N$ in the delocalized phase $h<0$. It asks for its exact asymptotic size when the free-end weights decay slowly enough.

**Model.** Two DNA strands of lengths $N$ and $M$ (not necessarily equal or complementary) are paired at the points of a bivariate renewal process $\tau=\{\tau_0=(0,0),\tau_1,\tau_2,\dots\}\subset\mathbb N_0^2$ with both coordinates strictly increasing. The inter-arrival law is

$$\mathbf P(\tau_1=(n,m))=K(n+m),\qquad K(n)=\frac{L(n)}{n^{1+\alpha}},\quad n\ge2,$$

with $L$ slowly varying (that is, $L(cn)/L(n)\to1$ as $n\to\infty$ for every $c>0$), $\alpha\ge1$ and $\sum_{n,m\ge1}K(n+m)=1$. Each contact is rewarded by $e^{h}$, $h\in\mathbb R$, so the constrained partition function is

$$Z^c_{N,M,h}=\sum_{n=1}^{N\wedge M}\ \sum_{\substack{l\in\mathbb N^n\\|l|=N}}\ \sum_{\substack{t\in\mathbb N^n\\|t|=M}}\ \prod_{i=1}^ne^{h}K(l_i+t_i),$$

where $N\wedge M=\min(N,M)$ and $|l|=l_1+\dots+l_n$. The free version $Z^f_{N,M,h}=\sum_{i\le N,j\le M}K_f(i)K_f(j)Z^c_{N-i,M-j,h}$ allows unbound end segments with weights $K_f(n)=\overline L(n)/n^{\overline\alpha}$ for $n\ge1$, where $\overline L$ is slowly varying and $\overline\alpha\in\mathbb R$, and $K_f(0)=1$.

**Notation.** For $\gamma>0$, $M\sim\gamma N$ means $N,M\to\infty$ with $M/N\to\gamma$, and $a_N\sim b_N$ means $a_N/b_N\to1$ in this limit.

**Theorem.** Let $\alpha>1$, $\gamma>0$ and $M\sim\gamma N$. For $h<0$ and $\overline\alpha<(1+\alpha)/2$, $Z^f_{N,M,h}\sim K_f(N)K_f(M)/(1-e^{h})$.

## Expansion

Writing the partition function through the bivariate renewal makes the model exactly solvable.

## Sources

- Giambattista Giacomin, Maha Khatib, "Generalized Poland-Scheraga denaturation model and two-dimensional renewal processes", arXiv:1510.07996 (2015), Theorem 1.6, part (2), <https://doi.org/10.48550/arXiv.1510.07996>.
