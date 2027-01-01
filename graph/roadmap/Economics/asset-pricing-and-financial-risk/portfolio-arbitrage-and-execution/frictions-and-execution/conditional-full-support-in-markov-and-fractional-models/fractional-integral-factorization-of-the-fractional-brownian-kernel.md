# Fractional integral factorization of the fractional Brownian kernel

**Theorem (Decreusefond and Üstünel, Theorem 2.1, as used in Proposition 4.2).** Let $T>0$ and let $X$ be fractional Brownian motion with Hurst parameter $H\in(0,1)\setminus\{1/2\}$ on $[0,T]$. A kernel $K_H$ in a same-filtration Brownian Volterra representation of $X$ can be chosen so that its integral operator, defined for $g\in L^2([0,T])$ and $t\in[0,T]$ by

$$
(\mathcal K_H g)(t)=\int_0^t K_H(t,s)g(s)\,ds,
$$

has the factorization below. For $\gamma>0$ and $h\in L^1([0,T])$, the left Riemann–Liouville integral is given for almost every $t\in[0,T]$ by

$$
(I_{0+}^{\gamma}h)(t)=\frac{1}{\Gamma(\gamma)}\int_0^t(t-s)^{\gamma-1}h(s)\,ds,
$$

where $\Gamma$ is the gamma function. For $a\in\mathbb R$ and a measurable function $h$ on $[0,T]$, write $M_a h$ for the function $s\mapsto s^a h(s)$ on $0<s\le T$. If $0<H<1/2$, then $\mathcal K_H$ equals the following composition up to a nonzero scalar, with equality almost everywhere on $[0,T]$ for each input:

$$
I_{0+}^{2H}\circ M_{1/2-H}\circ I_{0+}^{1/2-H}\circ M_{H-1/2}.
$$

If $1/2<H<1$, then $\mathcal K_H$ equals the following composition in the same sense, up to a nonzero scalar:

$$
I_{0+}^{1}\circ M_{H-1/2}\circ I_{0+}^{H-1/2}\circ M_{1/2-H}.
$$

## Depends on

- [Brownian Volterra representation of fractional Brownian motion](brownian-volterra-representation-of-fractional-brownian-motion.md)

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Section 4.2, proof of Proposition 4.2, definitions of the integral operators and lower-Hurst factorization on p. 512, and upper-Hurst factorization on p. 514, both citing Decreusefond and Üstünel, Theorem 2.1.
