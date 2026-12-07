# Positivity and boundedness in a delay CTL model

This page concerns the Nowak–Bangham model of target cells, infected cells, free virus and cytotoxic T lymphocytes with distributed infection and virus-production delays. It asks whether solutions that start from biologically meaningful histories stay meaningful and stay in a bounded region.

**Model.** Let $x,y,v,z$ be the concentrations of uninfected target cells, productively infected cells, free virus and virus-specific cytotoxic T lymphocytes (CTLs). Let $f_1$ on $[0,h_1]$ and $f_2$ on $[0,h_2]$ be nonnegative integrable delay kernels with $\int_0^{h_1}f_1=\int_0^{h_2}f_2=1$ (infection delay and virus-production delay). The Nowak–Bangham CTL model with distributed delays is

$$
\begin{aligned}
x'(t)&=s-dx(t)-kx(t)v(t),\\
y'(t)&=k_d\int_0^{h_1}f_1(\tau)x(t-\tau)v(t-\tau)\,d\tau-\delta y(t)-py(t)z(t),\\
v'(t)&=N_d\delta\int_0^{h_2}f_2(\tau)y(t-\tau)\,d\tau-\mu v(t),\\
z'(t)&=qy(t)z(t)-bz(t),
\end{aligned}
$$

with all parameters positive, $k_d\le k$ and $N_d\le N$ (survival during the delays). Here $s$ is the production rate and $d$ the death rate of uninfected cells, $k$ the infection rate, $\delta$ the death rate of infected cells, $N$ the number of virus particles produced by one infected cell, $\mu$ the clearance rate of virus, $p$ the rate at which CTLs kill infected cells, $q$ the CTL proliferation rate and $b$ the CTL decay rate. Initial data are continuous nonnegative histories of $x,y,v$ on $[-\bar h,0]$, $\bar h=\max\{h_1,h_2\}$, and $z(0)=z_0\ge0$.

**Lemma.** *(Positivity and dissipativity.)* Solutions are nonnegative, and eventually bounded by a constant independent of the initial data.

## Expansion

Boundedness follows from the functional $G=\frac{k_d}{k}\int_0^{h_1}f_1(\tau)x(t-\tau)d\tau+y+\frac pqz$, which satisfies $G'\le sk_d/k-\min\{d,\delta,b\}G$.

## Sources

- Yukihiko Nakata, "Global dynamics of cell mediated immunity in viral infection models with distributed delays", arXiv:1008.2518 (2010), Section 2.1 (positivity and boundedness lemma), <https://doi.org/10.48550/arXiv.1008.2518>.
