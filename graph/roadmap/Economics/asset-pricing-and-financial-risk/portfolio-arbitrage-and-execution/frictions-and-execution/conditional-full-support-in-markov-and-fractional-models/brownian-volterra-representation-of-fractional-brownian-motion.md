# Brownian Volterra representation of fractional Brownian motion

**Theorem (Decreusefond and Üstünel, Corollary 3.1, as used in Proposition 4.2).** Let $T>0$ and $H\in(0,1)$. Let $X$ be a centered Gaussian process with continuous paths on $[0,T]$ and covariance $\operatorname{Cov}(X_t,X_s)=\frac12(t^{2H}+s^{2H}-|t-s|^{2H})$ for $t,s\in[0,T]$. There are a standard Brownian motion $W$ on $[0,T]$ and a deterministic kernel $K_H(t,s)$, square-integrable in $s$ on $[0,t]$ for each $t\in[0,T]$, such that

$$
X_t=\int_0^t K_H(t,s)\,dW_s,\qquad 0\le t\le T.
$$

The completed, right-continuous natural filtrations of $W$ and $X$ coincide.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Section 4.2, p. 511, opening of the proof of Proposition 4.2, equation (27) and the accompanying citation of Decreusefond and Üstünel, Corollary 3.1.
