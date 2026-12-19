# Uniform model approximation of the admissible dualizing height

**Lemma (Ullmo, §2.1, Lemma 2.1).** Let $C$ be a smooth projective geometrically connected curve of genus $g\ge 2$ over a number field $K$. Let $\mathcal O_K$ be the ring of integers of $K$, let $\overline K$ be an algebraic closure, and suppose $C$ has a minimal regular semistable model $\mathcal X$ over $\mathcal O_K$. Write $\omega_{\mathrm{Ar}}$ and $\omega_a$ for the relative dualizing sheaf with the Arakelov and Zhang admissible metrics, respectively. Write $h_{\omega_a}(P)$ for the admissible degree at $P\in C(\overline K)$ divided by $[K(P):K]$, where $K(P)$ is the field of definition of $P$ over $K$.

There exist a sequence of finite extensions $(K_n)_{n\ge 1}$ of $K$ in $\overline K$ and a sequence of classes $L_n\in\operatorname{Pic}_{\mathrm{Ar}}(\mathcal X_n)\otimes_{\mathbb Z}\mathbb Q$. Here $\mathcal O_{K_n}$ is the ring of integers of $K_n$, $C_{K_n}=C\times_K K_n$, and $\mathcal X_n$ is the minimal regular model of $C_{K_n}$ over $\mathcal O_{K_n}$. The group $\operatorname{Pic}_{\mathrm{Ar}}(\mathcal X_n)$ consists of Arakelov-metrized line bundle classes. For every $n\ge 1$, the restriction of $L_n$ to the generic fiber agrees with the base change of $\omega_{\mathrm{Ar}}$ as a Hermitian line bundle class.

For $P\in C(\overline K)$, let $D_{n,i}$ be the Zariski closures in $\mathcal X_n$ of the closed points obtained by base-changing the closed point of $C$ defined by $P$ to $K_n$. The model height relative to $K$ is

$$
h_{L_n}(P)=\frac{1}{[K_n:K][K(P):K]}\sum_i\deg_{\mathrm{Ar}}(L_n|_{D_{n,i}}),
$$

where the Arakelov degree of the restricted metrized line bundle is extended $\mathbb Q$-linearly to rational classes. Then

$$
\sup_{P\in C(\overline K)}\bigl|h_{L_n}(P)-h_{\omega_a}(P)\bigr|\longrightarrow 0\qquad\text{as }n\to\infty.
$$

## Sources

- Emmanuel Ullmo, *Positivité et discrétion des points algébriques des courbes*, Annals of Mathematics (2) 147 (1998), no. 1, 167–179, §2.1 (height conventions and Lemma 2.1), <https://doi.org/10.2307/120987>.
