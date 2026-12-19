# Candes-Romberg-Tao exact recovery from partial Fourier measurements

For each fixed signal supported on at most $\alpha(M)\tau N/\log N$ points, if each discrete Fourier frequency is observed independently with probability $\tau$, the signal is the unique minimum-$\ell_1$ match with probability $1 - O(N^{-M})$.

Let $N \ge 2$, $\tau \in (0,1)$, and choose a random frequency set $\Omega \subseteq \mathbb{Z}_N$ by including each frequency independently with probability $\tau$. For $f \in \mathbb{C}^N$ with discrete Fourier transform $\hat f$, consider

$$
\min_{g \in \mathbb{C}^{N}}\|g\|_{1} \quad \text{subject to} \quad \hat g(\omega) = \hat f(\omega) \ \text{ for all } \omega \in \Omega .
$$

**Theorem (Candes-Romberg-Tao).** For every $M > 0$ there are $\alpha(M) > 0$ and $C_M$ such that for every fixed $f \in \mathbb{C}^N$ whose support $T$ satisfies $|T| \le \alpha(M)\,\tau N/\log N$,

$$
\Pr_\Omega\big( f \text{ is the unique minimizer} \big) \ge 1 - C_MN^{-M} .
$$

The signal $f$ is fixed before $\Omega$ is drawn; no statement uniform over all signals with support $T$ is made.

## Expansion

Uniqueness follows from a dual certificate: a trigonometric polynomial with frequencies in $\Omega$ that equals the sign of $f$ on $T$ and has modulus strictly below one off $T$, together with injectivity of the partial Fourier matrix on vectors supported on $T$. The certificate is built from the restricted Fourier matrices, and moment (trace) bounds for random submatrices under Bernoulli sampling show that the relevant Neumann series converges with probability $1 - O(N^{-M})$ when $|T| \lesssim \tau N/\log N$. No universal necessity of the logarithmic factor is asserted here. A good expansion adds pages for dual certificates and for the moment method for random partial Fourier matrices.

## Depends on

- [Positive-sign normalized Fourier unitary](../../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/finite-fourier-matrices/dft-unitary-pos.md)
- [Functions with small support and small Fourier support vanish](../../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/donoho-stark-uncertainty-principle/eq-zero-of-card-mul-card-lt-card.md)

## Proof depends on

- [Positive-sign normalized Fourier unitary](../../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/finite-fourier-matrices/dft-unitary-pos.md)
- [Functions with small support and small Fourier support vanish](../../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/donoho-stark-uncertainty-principle/eq-zero-of-card-mul-card-lt-card.md)

## Sources

- Emmanuel J. Candes, Justin Romberg, Terence Tao, *Robust uncertainty principles: exact signal reconstruction from highly incomplete frequency information*, IEEE Transactions on Information Theory 52(2) (2006), Theorem 1.3 (Bernoulli frequency sampling, support bound alpha(M) tau N / log N, failure O(N^{-M})). <https://doi.org/10.1109/tit.2005.862083>
