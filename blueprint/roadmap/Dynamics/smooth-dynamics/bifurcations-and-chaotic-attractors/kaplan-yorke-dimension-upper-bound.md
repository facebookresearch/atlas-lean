# Ledrappier's Kaplan–Yorke dimension upper bound

Let $f : M \to M$ be a $C^2$ diffeomorphism of a compact Riemannian surface and let $\mu$ be an ergodic $f$-invariant Borel probability measure with Lyapunov exponents $\lambda_1 > 0 > \lambda_2$ and $\lambda_1 + \lambda_2 < 0$. Then $\dim_H(\mu) \le D_{\mathrm{KY}}(\mu) = 1 + \lambda_1 / |\lambda_2|$, with equality exactly when $h_\mu(f) = \lambda_1$.

## Statement

Let $M$ be a compact smooth Riemannian surface, let $f : M \to M$ be a $C^2$ diffeomorphism, and let $\mu$ be an ergodic $f$-invariant Borel probability measure with Lyapunov exponents satisfying $\lambda_1 > 0 > \lambda_2$ and $\lambda_1 + \lambda_2 < 0$. Write

$$
\dim_H(\mu) = \inf\bigl\{\dim_H(Y) : Y \subseteq M \text{ Borel},\; \mu(Y) = 1\bigr\}.
$$

Then:

1. (**Upper bound.**)

    $$
    \dim_H(\mu) \le D_{\mathrm{KY}}(\mu) = 1 + \frac{\lambda_1}{|\lambda_2|}.
    $$

2. (**Exact equality for SRB measures.**) Equality $\dim_H(\mu) = 1 + \lambda_1 / |\lambda_2|$ holds if and only if $h_\mu(f) = \lambda_1$ (in particular, whenever $\mu$ is an SRB measure).

More generally, on a compact Riemannian manifold of any dimension $d \ge 2$, Ledrappier (1981) proved that for any $C^2$ diffeomorphism and ergodic invariant measure $\mu$ with Lyapunov spectrum $\lambda_1 \ge \cdots \ge \lambda_d$, the Hausdorff dimension of $\mu$ satisfies $\dim_H(\mu) \le D_{\mathrm{KY}}(\mu)$.

## Proof idea

In dimension $2$, Young's entropy–dimension–Lyapunov identity gives

$$
\dim_H(\mu) = h_\mu(f)\left(\frac{1}{\lambda_1} + \frac{1}{|\lambda_2|}\right) = \frac{h_\mu(f)}{\lambda_1}\left(1 + \frac{\lambda_1}{|\lambda_2|}\right).
$$

By the Margulis–Ruelle inequality, $h_\mu(f) \le \lambda_1$, so dividing by $\lambda_1 > 0$ yields $\dim_H(\mu) \le 1 + \lambda_1 / |\lambda_2| = D_{\mathrm{KY}}(\mu)$, with equality if and only if $h_\mu(f) = \lambda_1$ (which holds for SRB measures by Pesin's formula). For general dimension $d \ge 2$, Ledrappier covers Pesin regular sets by dynamical ellipsoids scaled by singular values $\sigma_k(Df^n)$ and bounds the Carathéodory cover exponent by $D_{\mathrm{KY}}(\mu)$.

## Depends on

- [Kaplan–Yorke (Lyapunov) dimension](kaplan-yorke-lyapunov-dimension.md)
- [Hausdorff dimension of a measure](../entropy-dimension-and-lyapunov-exponents/dim-measure.md)
- [Physical and Sinai–Ruelle–Bowen measures](physical-srb-measure.md)

## Proof depends on

- [Kaplan–Yorke (Lyapunov) dimension](kaplan-yorke-lyapunov-dimension.md)
- [Young's entropy–dimension–Lyapunov formula (planar case)](../entropy-dimension-and-lyapunov-exponents/entropy-dimension-lyapunov.md)
- [Margulis–Ruelle inequality (planar case)](../entropy-dimension-and-lyapunov-exponents/margulis-ruelle.md)
- [Pesin entropy formula (planar case)](../entropy-dimension-and-lyapunov-exponents/pesin-formula.md)

## Sources

- F. Ledrappier, ["Some relations between dimension and Lyapounov exponents"](https://doi.org/10.1007/BF01208277), *Communications in Mathematical Physics* 81 (1981), no. 2, 229–238, Theorem 1 (general upper bound $\dim_H(\mu) \le D_{\mathrm{KY}}(\mu)$).
- L.-S. Young, ["Dimension, entropy and Lyapunov exponents"](https://doi.org/10.1017/S0143385700009615), *Ergodic Theory and Dynamical Systems* 2 (1982), no. 1, 109–124, Theorem 4.4 and Corollary 4.4.1.
