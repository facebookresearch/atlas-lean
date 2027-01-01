# A positive offset controls false-positive volume on the density plateau

**Lemma (Rigollet–Vert, proof of Theorem 3.1 following (3.6)).** Let $p$ be a probability density with respect to a positive $\sigma$-finite measure $Q$ on $\mathcal X$, and fix $\lambda>0$. Let $\hat p_n$ be a density estimator jointly measurable in the sample and evaluation point, constructed from an i.i.d. sample of size $n$ from $p$, with sample law $\mathbb P_p$ and expectation $\mathbb E_p$. For $\eta,\varphi_n,\Delta,c_3,c_4,c_\varphi>0$, suppose that for $Q$-almost every $x\in D_p(\eta)=\{x\in\mathcal X:|p(x)-\lambda|<\eta\}$,

$$
\mathbb P_p(|\hat p_n(x)-p(x)|\ge\delta)\le c_3\exp[-c_4(\delta/\varphi_n)^2],\qquad c_\varphi\varphi_n<\delta<\Delta.
$$

Choose a positive offset $\ell_n$ with $c_\varphi\varphi_n<\ell_n<\Delta$. Then the estimate $\tilde\Gamma_n=\{\hat p_n\ge\lambda+\ell_n\}$ satisfies

$$
\mathbb E_p Q(\tilde\Gamma_n\cap\{p=\lambda\})
\le c_3 Q(\{p=\lambda\})\exp[-c_4(\ell_n/\varphi_n)^2].
$$

The strict target $\{p>\lambda\}$ contains no plateau points. The plateau $\{p=\lambda\}$ lies in $D_p(\eta)$ because $\eta>0$. Inclusion in $\tilde\Gamma_n$ at a plateau point requires an upward estimation error of at least $\ell_n$, so integrating the local tail bound over the plateau gives the inequality. In particular, for $n\ge2$ and $\ell_n=c\varphi_n\sqrt{\log n}$ with $c>0$ and $\ell_n$ in the stated deviation range, the right-hand side is at most $(c_3/\lambda)n^{-c_4c^2}$, since $Q(\{p=\lambda\})\le1/\lambda$.

## Sources

- P. Rigollet and R. Vert, *Optimal rates for plug-in estimators of density level sets*, Bernoulli 15(4) (2009), Definition 3.1, p. 1160, and proof of Theorem 3.1 following equation (3.6), p. 1161. <https://doi.org/10.3150/09-BEJ184>
