# Conditional Gaussian law of fractional Brownian motion

**Lemma (Guasoni, Rásonyi and Schachermayer, proof of Proposition 4.2).** Let $T>0$ and let $X$ be fractional Brownian motion with Hurst parameter $H\in(0,1)$ on $[0,T]$. Choose a same-filtration Brownian Volterra representation $(W,K_H)$ of $X$. Fix $v\in[0,T]$, and let $\mathcal F_v$ be the time-$v$ sigma-field of the completed, right-continuous natural filtration of $X$. For $t\in[v,T]$ set

$$
c_t=\int_0^v K_H(t,u)\,dW_u,\qquad Y_t=\int_v^t K_H(t,u)\,dW_u.
$$

Take continuous versions of $c$ and $Y$. For almost every outcome $\omega$, the conditional law of $X|_{[v,T]}$ given $\mathcal F_v$, as a law on $C([v,T],\mathbb R)$, is the law of the centered Gaussian process $Y$ translated by the conditional mean path $c(\omega)$. Its deterministic covariance is

$$
\operatorname{Cov}(Y_t,Y_s)=\int_v^{\min(t,s)} K_H(t,u)K_H(s,u)\,du,\qquad t,s\in[v,T].
$$

## Depends on

- [Brownian Volterra representation of fractional Brownian motion](brownian-volterra-representation-of-fractional-brownian-motion.md)

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Section 4.2, pp. 511–512, proof of Proposition 4.2, equation (28) and the following paragraph.
