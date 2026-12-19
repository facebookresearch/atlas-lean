# Rigollet-Vert optimal rates for plug-in density level set estimators

Plug-in level set estimators built from kernel density estimates attain minimax rates in excess mass and, with a positive offset, in symmetric difference up to a logarithmic factor, under local Hölder smoothness and a $\gamma$-exponent margin condition with $\gamma\beta\le1$.

**Theorem (Rigollet–Vert).** Let $X_1,\dots,X_n$ be i.i.d. with density $p$ on $\mathcal X\subseteq\mathbb R^d$ with respect to Lebesgue measure $Q$, fix $\lambda>0$, and let $\Gamma=\Gamma_p(\lambda)=\{p>\lambda\}$. Write $d_\Delta(G,\Gamma)=Q(G\triangle\Gamma)$ and $d_H(G,\Gamma)=\int_{G\triangle\Gamma}|p-\lambda|\,dQ$. Say $p$ has $\gamma$-exponent at level $\lambda$ if $Q(\{0<|p-\lambda|\le\varepsilon\})\le c_0\varepsilon^\gamma$ for $0<\varepsilon\le\varepsilon_0$ (flat parts $\{p=\lambda\}$ are allowed). For positive $\beta,L,r,\gamma,\beta',L^*$ let $\mathcal P_\Sigma$ be the class of densities $p$ for which there is $\eta>0$ such that (i) $p$ is $(\beta,L,r)$-Hölder at almost every point of $D(\eta)=\{\lambda-\eta<p<\lambda+\eta\}$, (ii) $p$ is $(\beta',L,r)$-Hölder at almost every point outside $D(\eta)$, (iii) $p$ has $\gamma$-exponent at level $\lambda$, and (iv) $p\le L^*$. Let $\hat p_n$ be the kernel density estimator with a $\max(\beta,\beta')$-valid kernel and bandwidth $h_n$, and $\tilde\Gamma=\{\hat p_n\ge\lambda+\ell_n\}$.

1. (upper bounds; Corollary 4.1) If $\gamma\min(\beta,1)\le1$, then for any $c_h>0$ and suitable $c_\ell$, for $n\ge2$,

$$
\sup_{\mathcal P_\Sigma}\mathbb E\,d_H(\Gamma,\tilde\Gamma)\le C\,n^{-\frac{(1+\gamma)\beta}{2\beta+d}}\quad\text{for }0\le\ell_n\le Cn^{-\frac{\beta}{2\beta+d}},\ h_n=c_hn^{-\frac1{2\beta+d}},
$$

$$
\sup_{\mathcal P_\Sigma}\mathbb E\,d_\Delta(\Gamma,\tilde\Gamma)\le C\Big(\frac{n}{\log n}\Big)^{-\frac{\gamma\beta}{2\beta+d}}\quad\text{for }\ell_n=c_\ell n^{-\frac{\beta}{2\beta+d}}\sqrt{\log n},\ h_n=c_h\Big(\frac{n}{\log n}\Big)^{-\frac1{2\beta+d}}.
$$

2. (lower bounds; Theorem 5.1) Let $\mathcal X=[0,1]^d$ and $\gamma\beta\le1$. There exist class constants $L,r,\beta',L^*$ (with $L^*>\lambda$) and margin constants $c_0,\varepsilon_0$, depending on $\beta,\gamma,\lambda,d$, such that the class $\mathcal P_\Sigma^{\mathrm{lb}}$ defined by (i)–(iv) with these constants contains the source's hard family of densities taking values on both sides of $\lambda$, and for every $n\ge2$ and every estimator $\hat G_n$,

$$
\sup_{\mathcal P_\Sigma^{\mathrm{lb}}}\mathbb E\,d_H(\Gamma,\hat G_n)\ge c\,n^{-\frac{(1+\gamma)\beta}{2\beta+d}},\qquad\sup_{\mathcal P_\Sigma^{\mathrm{lb}}}\mathbb E\,d_\Delta(\Gamma,\hat G_n)\ge c\Big(\frac{n}{\log n}\Big)^{-\frac{\gamma\beta}{2\beta+d}}.
$$

Hence, over any class $\mathcal P_\Sigma$ of part 1 that contains $\mathcal P_\Sigma^{\mathrm{lb}}$, the plug-in estimators are minimax optimal in both pseudo-distances when $\gamma\beta\le1$ (which implies the condition of part 1). The lower bound is not claimed for arbitrary constants: for instance, if $L^*<\lambda$ every density in the class has empty strict level set and the empty estimator has zero risk. The positive offset is what removes a flat part $\{p=\lambda\}$ from the estimate with high probability.

## Expansion


Local pointwise convergence supplies two deviation scales: a sharper one near the level and a global one for errors farther away. The dyadic bound controls the near-level false-negative contribution to excess mass. The loss comparison separates symmetric difference into an off-plateau term controlled by excess mass and a plateau term controlled by the positive offset. It remains to establish both deviation scales for the kernel estimator, complete the false-positive and far-from-level estimates, and work through the paired-bump packings and information bounds for the two minimax lower bounds.

## Depends on

- [Kernel density estimator](../../../../Probability/nonparametric-survival/kernel-bias/kernel-density-estimation/kde.md)

## Proof depends on

- [Kernel density estimator](../../../../Probability/nonparametric-survival/kernel-bias/kernel-density-estimation/kde.md)
- [Local pointwise convergence of a density estimator](local-pointwise-convergence-of-a-density-estimator.md)
- [Symmetric-difference loss off the density plateau](symmetric-difference-loss-off-the-density-plateau.md)
- [Dyadic excess-mass bound near the density level](dyadic-excess-mass-bound-near-the-density-level.md)
- [A positive offset controls false-positive volume on the density plateau](positive-offset-controls-density-plateau-volume.md)

## Sources

- P. Rigollet and R. Vert, *Optimal rates for plug-in estimators of density level sets*, Bernoulli 15(4) (2009), Definitions 2.1 and 4.1, Proposition 2.1, Corollary 4.1 and Theorem 5.1. <https://doi.org/10.3150/09-BEJ184>
