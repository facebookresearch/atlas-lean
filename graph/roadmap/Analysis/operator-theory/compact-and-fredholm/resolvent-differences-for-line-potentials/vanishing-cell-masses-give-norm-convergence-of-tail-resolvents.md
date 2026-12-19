# Vanishing cell masses give norm convergence of tail resolvents

**Lemma (Teschl, §9.7, proof of Lemma 9.35, pp. 251–252).** Let $q$ be real and locally integrable on $\mathbb R$, with $\int_j^{j+1}|q(x)|\,dx\to 0$ as $|j|\to\infty$ through integers. For each integer $n\ge 1$, let $q_n(x)=q(x)\mathbf{1}_{\{|x|>n\}}$ and let $H_{q_n}$ be the self-adjoint operator on $L^2(\mathbb R)$ associated with the form $\|u'\|_2^2+\int_{\mathbb R}q_n(x)|u(x)|^2\,dx$ on $H^1(\mathbb R)$. Let $H_0=-d^2/dx^2$ be the free operator and $I$ the identity. For every fixed $\lambda>2$, the point $-\lambda$ is below the spectrum of $H_{q_n}$ for all sufficiently large $n$, and

$$
(H_{q_n}+\lambda I)^{-1}\longrightarrow (H_0+\lambda I)^{-1}
$$

in operator norm as $n\to\infty$.

## Proof

Set $M_n=\sup_{j\in\mathbb Z,\,|j|\ge n}\int_j^{j+1}|q(x)|\,dx$. These suprema tend to zero, and the absolute mass of $q_n$ on each integer unit interval is at most $M_n$. On each such interval, (9.119) with parameter $1$ bounds the supremum of $|u|^2$ by the integral of $|u'|^2+2|u|^2$ there. Multiplying by the interval mass and summing, as in Teschl’s proof of Lemma 9.33, gives

$$
\int_{\mathbb R}|q_n(x)||u(x)|^2\,dx\le M_n\bigl(\|u'\|_2^2+2\|u\|_2^2\bigr),\qquad u\in H^1(\mathbb R).
$$

For $M_n<1$, since $\lambda>2$, the shifted tail form satisfies

$$
\begin{aligned}
\|u'\|_2^2+\int_{\mathbb R}q_n(x)|u(x)|^2\,dx+\lambda\|u\|_2^2
&\ge (1-M_n)\bigl(\|u'\|_2^2+\lambda\|u\|_2^2\bigr)\\
&\ge (1-M_n)\lambda\|u\|_2^2.
\end{aligned}
$$

Thus $\inf\sigma(H_{q_n})\ge -\lambda+(1-M_n)\lambda>-\lambda$. Write $R_0=(H_0+\lambda I)^{-1}$. For $u=R_0^{1/2}f$, the shifted free form $\|u'\|_2^2+\lambda\|u\|_2^2$ equals $\|f\|_2^2$. With the inner product linear in its second argument, define $C_n$ on $L^2(\mathbb R)$ by

$$
\langle f,C_n g\rangle=-\int_{\mathbb R}q_n(x)\overline{(R_0^{1/2}f)(x)}(R_0^{1/2}g)(x)\,dx.
$$

Cauchy–Schwarz with the weight $|q_n|$, followed by the form estimate, bounds the right-hand side in absolute value by $M_n\|f\|_2\|g\|_2$. Since $q_n$ is real, this bounded form defines a self-adjoint operator, so $\|C_n\|=\sup_{\|f\|_2=1}|\langle f,C_n f\rangle|\le M_n$.

For $M_n<1$, Teschl’s form-resolvent identity (Theorem 6.25, (6.44)) gives

$$
(H_{q_n}+\lambda I)^{-1}=R_0^{1/2}(I-C_n)^{-1}R_0^{1/2}.
$$

Subtracting $R_0$ and using $(I-C_n)^{-1}-I=(I-C_n)^{-1}C_n$ bounds the norm of the difference by $\|R_0\|M_n/(1-M_n)$, which tends to zero.

## Depends on

- [Whole-line potential form from unit-interval masses](whole-line-potential-form-from-unit-interval-masses.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=263), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.7, (9.118) for the free form and (9.119) in Lemma 9.32, p. 250; proof of Lemma 9.33, p. 251; (9.123) and the tail form-resolvent argument in the proof of Lemma 9.35, pp. 251–252; §6.5, Theorem 6.25, (6.42) and (6.44), p. 176.
