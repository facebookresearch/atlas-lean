# The Fricke sign of a newform of squarefree level

Let $f=\sum a_nq^n$ be a normalized newform of weight $2$ and squarefree level $N$, and let $\varepsilon\in\{-1,1\}$ be its [Fricke eigenvalue](../../../../../zeta-l-functions/root-number-and-parity/fricke-eigenvalue-of-a-newform.md), $f\mid_2W_N=\varepsilon f$, where $(f\mid_2W_N)(\tau)=N^{-1}\tau^{-2}f(-1/(N\tau))$; this page writes the sign with that convention. Then

$$\varepsilon=\prod_{p\mid N}(-a_p).$$

The proof has three steps.

1. For each prime $p\mid N$ we have $p\parallel N$, because $N$ is squarefree. So the Atkin–Lehner involution $W_p$ acts on $f$ by a sign $w_p\in\{-1,1\}$, and $a_p=-w_p$.
2. Let $Q_1$ and $Q_2$ be exact divisors of $N$ with $\gcd(Q_1,Q_2)=1$. The product of an Atkin–Lehner matrix for $Q_1$ and one for $Q_2$ is an element of $\Gamma_0(N)$ times an Atkin–Lehner matrix for $Q_1Q_2$, by a $2\times2$ matrix computation. So $W_{Q_1}W_{Q_2}=W_{Q_1Q_2}$ on forms for $\Gamma_0(N)$. An Atkin–Lehner matrix for $Q=1$ lies in $\Gamma_0(N)$, and one for $Q=N$ is the Fricke matrix times an element of $\Gamma_0(N)$, so $W_1$ is the identity and $W_N$ is the Fricke involution.
3. By induction over the primes dividing $N$, $f\mid_2W_N=\prod_{p\mid N}w_p\,f=\prod_{p\mid N}(-a_p)\,f$. Comparing with $f\mid_2W_N=\varepsilon f$ and $a_1=1$ gives $\varepsilon=\prod_{p\mid N}(-a_p)$.

## Depends on

- [Old and new subspaces of cusp forms on Γ0(N)](old-and-new-subspaces-of-cusp-forms-on-gamma0.md), for normalized newforms
- [Fricke eigenvalue of a newform](../../../../../zeta-l-functions/root-number-and-parity/fricke-eigenvalue-of-a-newform.md), for the sign $\varepsilon$
- [q-expansion coefficients](../../../fourier-expansions-of-modular-forms/q-coeff.md), for $a_p$

## Proof depends on

- [Hecke eigenvalues of a newform at primes dividing the level](hecke-eigenvalues-of-a-newform-at-primes-dividing-the-level.md), for $W_pf=w_pf$ and $a_p=-w_p$ when $p\parallel N$
- [Atkin–Lehner matrices $W_Q$](../../../atkin-lehner-involutions/atkin-lehner-datum.md) and [Atkin–Lehner slash](../../../atkin-lehner-involutions/al-slash.md), for the matrices $W_Q$ and their composition
- [Fricke involution on forms of level $N$](../../../the-fricke-involution-on-modular-forms-of-level/fricke.md), for $W_N$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §2.1 (p. 313): "Il existe $\varepsilon \in \{-1, 1\}$ tel que $f(-\frac{1}{N\tau}) = -\varepsilon N \tau^2 f(\tau)$ … Lorsque $N$ est sans facteurs carrés, on a $\varepsilon = -\prod_{p \mid N} (-a_p)$", his $\varepsilon$ being $-1$ times the one here, [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).
- E. M. Baruch and S. Purkait, *Hecke algebras, new vectors and new forms on Γ0(m)*, arXiv:1503.02767v1 (2015), §5.1, p. 19: for squarefree $N$, the operator $W_p$ given by a matrix $\begin{pmatrix}p\beta&1\\N\gamma&p\end{pmatrix}$ with $p^2\beta-N\gamma=p$, and the proof of Lemma 5.1 (on a newform, $W_pf=\lambda(p)f$ with $\lambda(p)=\pm1$, and $U_pf=-\lambda(p)p^{k-1}f$ in weight $2k$), https://arxiv.org/abs/1503.02767
- S. V. Deo and A. Medvedovsky, *Newforms mod p in squarefree level, with applications to Monsky's Hecke-stable filtration* (2022), §3.3.1, p. 6 (the statement $a_\ell(f)=-\varepsilon(f)\ell^{(k-2)/2}$), https://par.nsf.gov/servlets/purl/10319126
- W. Stein, *Newforms and Euler Products*, Math 252 lecture notes, 11/10/2003, §11.1, p. 96, for the definition of the Atkin–Lehner operators $W^M_q$, https://wstein.org/edu/Fall2003/252/lectures/11-10-03/11-10-03.pdf
