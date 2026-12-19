# Local pointwise convergence of a density estimator

**Definition (adapted from Rigollet–Vert, Definition 3.1).** Let $\mathcal P$ be a class of probability densities on $\mathcal X$ with respect to a positive $\sigma$-finite measure $Q$. Let $(\hat p_n)_{n\ge1}$ be a sequence of real-valued density estimators jointly measurable in the sample and evaluation point on $\mathcal X$, with $\hat p_n$ constructed from an i.i.d. sample of size $n$. At each sample size $n\ge1$, write $\mathbb P_p$ for the sample law under $p\in\mathcal P$. Fix a level $\lambda>0$, a band width $\eta>0$, a deviation cutoff $\Delta>0$, and positive nonincreasing sequences $\varphi=(\varphi_n)_{n\ge1}$ and $\psi=(\psi_n)_{n\ge1}$. Write $D_p(\eta)=\{x\in\mathcal X:|p(x)-\lambda|<\eta\}$.

The sequence is $(\varphi,\psi)$-locally pointwise convergent in the band, in the per-density sense, if there are positive constants $c_1,c_2,c_\psi,c_3,c_4,c_\varphi$ shared by all densities, sample sizes, and points. For each $p\in\mathcal P$ and for $Q$-almost every $x\in\mathcal X$, the global bound holds for every $n\ge1$ and every $\delta$ with $c_\psi\psi_n<\delta<\Delta$:

$$
\mathbb P_p(|\hat p_n(x)-p(x)|\ge\delta)\le c_1\exp[-c_2(\delta/\psi_n)^2].
$$

For each $p\in\mathcal P$ and for $Q$-almost every $x\in D_p(\eta)$, the local bound holds for every $n\ge1$ and every $\delta$ with $c_\varphi\varphi_n<\delta<\Delta$:

$$
\mathbb P_p(|\hat p_n(x)-p(x)|\ge\delta)\le c_3\exp[-c_4(\delta/\varphi_n)^2].
$$

The source places the supremum over $p\in\mathcal P$ inside the almost-everywhere condition; the per-density version allows the exceptional null sets to depend on $p$ and suffices for the Fubini steps in the proof of Theorem 3.1 and Appendix A.1.

## Sources

- P. Rigollet and R. Vert, *Optimal rates for plug-in estimators of density level sets*, Bernoulli 15(4) (2009), Definition 3.1, equations (3.1)–(3.2), p. 1160; proof of Theorem 3.1 following (3.6), p. 1161; Appendix A.1, between (A.3) and (A.4), p. 1171. <https://doi.org/10.3150/09-BEJ184>
