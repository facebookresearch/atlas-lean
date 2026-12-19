# Support of the fractional Brownian innovation

**Lemma (Gaussian support theorem as applied in the proof of Proposition 4.2).** Let $T>0$ and let $X$ be fractional Brownian motion with Hurst parameter $H\in(0,1)$ on $[0,T]$. Choose a same-filtration Brownian Volterra representation $(W,K_H)$ of $X$. Fix $v\in[0,T]$ and use the continuous version of $Y_t=\int_v^t K_H(t,s)\,dW_s$ for $t\in[v,T]$. In the space of continuous real paths on $[v,T]$ that vanish at $v$, the support of the law of $Y$ is the uniform-norm closure of

$$
\left\{t\mapsto\int_v^t K_H(t,s)g(s)\,ds\;:\;g\in L^2([v,T])\right\}.
$$

The set inside the closure is the reproducing kernel Hilbert space of $Y$, viewed as a set of paths. Thus full support is equivalent to uniform density of this kernel range.

## Depends on

- [Brownian Volterra representation of fractional Brownian motion](brownian-volterra-representation-of-fractional-brownian-motion.md)
- [Conditional Gaussian law of fractional Brownian motion](conditional-gaussian-law-of-fractional-brownian-motion.md)

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Section 4.2, p. 512, proof of Proposition 4.2, application of Theorem 3 of their reference 27 and the displayed description of the reproducing kernel Hilbert space.
