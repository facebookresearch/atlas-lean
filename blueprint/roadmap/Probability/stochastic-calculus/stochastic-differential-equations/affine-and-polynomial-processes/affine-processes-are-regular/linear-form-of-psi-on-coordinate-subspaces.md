# Linear form of the exponent on coordinate subspaces

Let $X$ be a stochastically continuous [affine process](affine-process-kst.md) with exponent $\psi$. Let $K \subseteq \{1, \dots, d\}$,
$k \in \{1, \dots, d\}$ and $t_n \downarrow 0$, let $\Omega_K = \{y \in \mathbb{R}^d : y_i = 0 \text{ for } i \notin K\}$, and suppose that
$\mathrm{Re}\,\psi_k(t_n, iy) = 0$ for all $y \in \Omega_K$ and $n \in \mathbb{N}$. Then there are vectors $\zeta_k(t_n) \in \mathbb{R}^{|K|}$ and an increasing sequence of
positive numbers $R_n \uparrow \infty$ such that $\psi_k(t_n, iy) = \langle\zeta_k(t_n), iy_K\rangle$ for all $y \in \Omega_K$ with $|y| < R_n$.

## Depends on

- [Affine process with a possibly vanishing transform](affine-process-kst.md)

## Proof depends on

- [An inequality for positive definite functions](positive-definite-function-inequality.md)
- [Semi-flow properties of the transform of an affine process](semi-flow-properties-of-the-transform.md)

The source applies the inequality for positive definite functions to $y \mapsto e^{c\psi_k(t_n, iy)}$, which is positive definite as a normalized
characteristic function of the possibly defective law of $X_{t_n}$ under $\mathbb P^{ce_k}$; it uses continuity in $t$ to get $\psi_k(t_n, 0) = 0$ for large
$n$, derives that $\mathrm{Im}\,\psi_k(t_n, i\,\cdot)$ is additive on the ball of radius $R_n$, and concludes linearity from the continuous solutions of
Cauchy's equation. The positive definiteness of characteristic functions of sub-probability measures on $\mathbb{R}^d$ and the linearity of
continuous solutions of Cauchy's equation on a ball are not linked from this page.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- Martin Keller-Ressel, Walter Schachermayer and Josef Teichmann, "Affine processes are regular", *Probability Theory and Related Fields* 151(3–4):591–611, 2011, <https://doi.org/10.1007/s00440-010-0309-4>, Section 3, Lemma 3.1 and its proof. Read in the publisher's free-to-read published version.
