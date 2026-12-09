# Nesterenko's linear-independence criterion

Let $s \ge 1$, let $\theta_1, \dots, \theta_s \in \mathbb{R}$, and let $\alpha, \beta \in \mathbb{R}$ satisfy $0 < \alpha < 1$ and $\beta > 1$. Suppose that for each integer $n \ge 1$ there is an integer linear form $\ell_n(X_1, \dots, X_s) = \sum_{j=1}^{s} p_{j,n} X_j$ with $p_{j,n} \in \mathbb{Z}$ such that

$$
\limsup_{n \to \infty} |p_{j,n}|^{1/n} \le \beta \quad \text{for all } j \in \{1, \dots, s\}
$$

and

$$
\lim_{n \to \infty} |\ell_n(\theta_1, \dots, \theta_s)|^{1/n} = \alpha.
$$

Then the $\mathbb{Q}$-vector space spanned by $\theta_1, \dots, \theta_s$ inside $\mathbb{R}$ satisfies

$$
\dim_{\mathbb{Q}} \operatorname{span}_{\mathbb{Q}}\{\theta_1, \dots, \theta_s\} \ge 1 - \frac{\log \alpha}{\log \beta}.
$$

Here $\log$ denotes the natural logarithm. The exact limit (rather than an upper limit alone) for $|\ell_n(\theta_1, \dots, \theta_s)|^{1/n}$ is essential because it enforces nonvanishing and prevents the linear forms from decaying faster than $\alpha^n$ (in particular ruling out the identically zero form, which satisfies every upper bound).

## Depends on

- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

- [Linearly independent family](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof route

Reduce to a $\mathbb{Q}$-basis $\omega_1, \dots, \omega_d$ of $\operatorname{span}_{\mathbb{Q}}\{\theta_1, \dots, \theta_s\}$ (clearing rational denominators so the coefficients grow at most like $\beta^{n(1+o(1))}$). View each form as a hyperplane in $\mathbb{R}^d$ close to the line $\mathbb{R} \omega$ where $\omega = (\omega_1, \dots, \omega_d)$. By induction on the dimension $r$ of subspaces $V \subset \mathbb{R}^d$ defined over $\mathbb{Q}$ (using the exterior-power height $H(V)$ and the distance $\operatorname{dist}(V, \omega)$), intersecting $V$ with a hyperplane $\ker \ell_n$ that does not contain $V$ lowers the dimension by $1$ while controlling $H(V \cap \ker \ell_n)$ and $\operatorname{dist}(V \cap \ker \ell_n, \omega)$ through the exact lower and upper bounds $\alpha^{n(1 \pm \varepsilon)}$ on $|\ell_n(\omega)|$. After $d - 1$ steps a nonzero rational point close to $\omega$ forces $d \ge 1 - \log \alpha / \log \beta$.

## Sources

- Yu. V. Nesterenko, *On the linear independence of numbers*, *Vestnik Moskovskogo Universiteta*, Seriya I, Matematika, Mekhanika (1985), no. 1, pp. 46–49 (*Moscow University Mathematics Bulletin* 40 (1985), no. 1, pp. 69–74).
- K. Ball and T. Rivoal, [*Irrationalité d'une infinité de valeurs de la fonction zêta aux entiers impairs*](https://doi.org/10.1007/s002220100168), *Inventiones Mathematicae* 146 (2001), pp. 193–207, Proposition 1.
- S. Fischler, *Irrationalité de valeurs de zêta (d'après Apéry, Rivoal, …)*, *Séminaire Bourbaki* 910 (2002–2003), *Astérisque* 294 (2004), pp. 27–62 ([arXiv:math/0303066v1](https://arxiv.org/abs/math/0303066v1)), Théorème 6.
