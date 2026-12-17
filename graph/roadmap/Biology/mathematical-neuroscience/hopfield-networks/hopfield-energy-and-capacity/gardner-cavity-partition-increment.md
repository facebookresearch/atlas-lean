# Partition-function increment for inserting one pattern

Use the parameters and notation of Gaussian-smoothed Gardner Hamiltonian: dimension $d$, pattern count $p$, patterns $a^{(1)},\ldots,a^{(p)}$, margin $\kappa$, smoothing parameter $\varepsilon$, quadratic coefficient $z$, and field vector $b$. For each $B\subseteq\{1,\ldots,p\}$ let $Z_B=\int_{\mathbb R^d}e^{-\mathcal H_B(w)}\,dw$, with Lebesgue measure $dw$. Then $0<Z_B<\infty$: the Gaussian tail factors are positive and bounded by one, and the remaining weight is integrable since $z>0$. For each measurable $f:\mathbb R^d\to\mathbb R$ with $\int_{\mathbb R^d}|f(w)|e^{-\mathcal H_B(w)}\,dw<\infty$, write $\langle f\rangle_B=Z_B^{-1}\int_{\mathbb R^d}f(w)e^{-\mathcal H_B(w)}\,dw$. For $1\le\mu\le p$, set $A=\{1,\ldots,p\}\setminus\{\mu\}$ and define $g_\mu(w)=H\!\left((\kappa-d^{-1/2}a^{(\mu)}\cdot w)/\sqrt\varepsilon\right)$. With all parameters held fixed, the log partition-function increment is

$$
\log Z_{A\cup\{\mu\}}-\log Z_A=\log\langle g_\mu\rangle_A.
$$

Here $0<g_\mu(w)<1$, so the average is defined and its logarithm is finite.

## Depends on

- [Gaussian-smoothed Gardner Hamiltonian](gardner-smoothed-hamiltonian.md)

## Proof depends on

None.

## Sources

- M. Shcherbina and B. Tirozzi, "Rigorous Solution of the Gardner Problem", Communications in Mathematical Physics 234 (2003), 383–422, doi:10.1007/s00220-002-0783-3; arXiv:math-ph/0112003v1, §3, proof of Theorem 2, definition of the increment after equation (3.26) and its log-average expression in equation (3.27) (with the bounds in (3.28)).
