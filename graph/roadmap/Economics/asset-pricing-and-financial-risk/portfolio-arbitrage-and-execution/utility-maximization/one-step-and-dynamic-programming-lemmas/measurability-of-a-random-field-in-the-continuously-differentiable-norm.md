# Measurability of a random field in the continuously differentiable norm

**Lemma (Rásonyi and Stettner, proof of Lemma A.3).** Let $(\Omega,\mathcal F,P)$ be a probability space and let $K=[0,1]^2$. Write $C^1(K)$ for the space of continuous real-valued functions on $K$ that are continuously differentiable on the interior and whose first partial derivatives extend continuously to $K$. For $f\in C^1(K)$ and $i\in\{1,2\}$, write $\partial_i f$ for the extended derivative in coordinate $i$. Equip $C^1(K)$ with the Borel sigma-algebra induced by the norm

$$
\|f\|_{C^1(K)}=\sup_{z\in K}|f(z)|+\sup_{z\in K}|\partial_1 f(z)|+\sup_{z\in K}|\partial_2 f(z)|.
$$

Let $C:K\times\Omega\to\mathbb R$ satisfy that $C(z,\cdot)$ is $\mathcal F$-measurable for each $z\in K$. Suppose there is an event $\Omega_0\in\mathcal F$ with $P(\Omega_0)=1$ such that $C(\cdot,\omega)\in C^1(K)$ for every $\omega\in\Omega_0$. Then the map $X:\Omega\to C^1(K)$ given by $X(\omega)=C(\cdot,\omega)$ on $\Omega_0$ and the zero function elsewhere is measurable for this Borel sigma-algebra.

The three suprema in the norm formula, computed for $C(\cdot,\omega)$ on $\Omega_0$ and set to zero elsewhere, are therefore measurable. If the function supremum and the sum of the two derivative suprema have finite expectations under $P$, then $\mathbb E_P[\|X\|_{C^1(K)}]<\infty$.

## Sources

- M. Rásonyi and Ł. Stettner, “On utility maximization in discrete-time financial market models”, *The Annals of Applied Probability* 15(2):1367–1395, 2005, <https://doi.org/10.1214/105051605000000089>, IMS electronic reprint arXiv:math/0505243v1, p. 29, Appendix, Lemma A.3 and the measurability assertion in its proof.
