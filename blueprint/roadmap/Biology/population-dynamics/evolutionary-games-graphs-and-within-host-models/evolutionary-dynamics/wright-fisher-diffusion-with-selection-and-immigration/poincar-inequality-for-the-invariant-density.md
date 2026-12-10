# Poincaré inequality for the invariant density

This page concerns the two-species Wright–Fisher diffusion with immigration and positive selection. It bounds the Poincaré constant of the invariant law of this process, and it gives the rate at which the law of the process approaches that invariant law in $L^2$.

Consider the two-species Wright–Fisher diffusion with constant selection $s$, immigration rate $m>0$ and metacommunity proportion $p\in(0,1)$,

$$ dX_t=\big[m(p-X_t)+sX_t(1-X_t)\big]dt+\sqrt{2X_t(1-X_t)}\,dB_t,\qquad X_t\in[0,1], $$

where $B$ is a standard Brownian motion, with generator $\mathscr Lf=x(1-x)f''+[m(p-x)+sx(1-x)]f'$. Its invariant probability density is $\pi(x)=c\,x^{mp-1}(1-x)^{m(1-p)-1}e^{sx}$ on $0<x<1$, where $c$ makes $\int_0^1\pi(x)\,dx=1$. Here $\mathrm{Var}_\pi(f)=\int_0^1 f^2\pi\,dx-\big(\int_0^1 f\pi\,dx\big)^2$, and $P_tf(x)=E[f(X_t)\mid X_0=x]$ is the semigroup of the process. A median of $\pi$ is a point $M$ with $\int_0^M\pi\,dx\ge1/2$ and $\int_M^1\pi\,dx\ge1/2$. $C_P$ is the Poincaré constant, the smallest constant for which the inequality below holds for every smooth $f$.

**Proposition.** For $s>0$, $\pi$ satisfies the Poincaré inequality $\mathrm{Var}_\pi(f)\le C_P\int_0^1 f'(x)^2\,x(1-x)\,\pi(x)\,dx$ for every smooth function $f$ on $[0,1]$, with

$$ C_P\le\min\Big\{\frac{e^s}{m},\ \frac{8e^{(1-M)s}}{m}\Big\}, $$

where $M$ is a median of $\pi$. Hence the law of $X_t$ converges to $\pi$ exponentially fast in $L^2(\pi)$, $\mathrm{Var}_\pi(P_tf)\le e^{-2t/C_P}\mathrm{Var}_\pi(f)$.

## Expansion

For $s=0$ the generator is a Jacobi operator with spectral gap $m$, so $C_P=1/m$; the tilt $e^{sx}$ has oscillation $s$ on $[0,1]$, so the Holley–Stroock perturbation lemma gives $C_P\le e^s/m$, and a Hardy-type criterion around a median gives the second bound.

## Sources

- A. Personne, A. Guillin and F. Jabot, "On the Simpson index for the Moran process with random selection and immigration", arXiv:1809.08890 (2018), <https://doi.org/10.48550/arXiv.1809.08890>. Proposition 16. Published version: International Journal of Biomathematics 13 (2020) 2050046, <https://doi.org/10.1142/s1793524520500461>.
