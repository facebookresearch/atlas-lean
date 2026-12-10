# Derivative decay of the Wright–Fisher semigroup with mutation

Let $M \ge 1$ be an integer and $0 \le u, v \le 1$, and let $(Y_t)_{t \ge 0}$ be the diffusion on $I = [0, 1]$ with backward operator

$$L = \frac{x(1 - x)}{2M}\frac{d^2}{dx^2} + \bigl(-ux + v(1 - x)\bigr)\frac{d}{dx},$$

that is, $Y_t = Z_{t/M}$ for the [Wright–Fisher diffusion with mutation](../neutral-wright-fisher-martingale-problem/well-posedness-of-the-mutation-martingale-proble.md) $Z$ with $\theta_1 = 2Mv$ and $\theta_2 = 2Mu$. Let $T_t f(x) = \mathbb{E}_x[f(Y_t)]$ for $f$ continuous on $I$, and write $\|g\|$ for the maximum of $|g|$ on $I$ and $C^j(I)$ for the functions on $I$ with $j$ continuous derivatives. For every integer $j \ge 1$ and every $t \ge 0$, $T_t$ maps $C^j(I)$ into $C^j(I)$, and

$$\bigl\|(T_t f)^{(j)}\bigr\| \le e^{-\lambda_j t}\,\bigl\|f^{(j)}\bigr\| \quad \text{for every } f \in C^j(I), \qquad \lambda_j = \frac{j(j - 1)}{2M} + j(u + v).$$

## Proof sketch

The generator of $(T_t)$ agrees with $L$ on $C^2(I)$, $\lim_{t \to 0+}\|t^{-1}(T_t f - f) - Lf\| = 0$, and from this Ethier and Norman deduce that $T_t$ maps $C^j(I)$ into itself, by Theorem 1, or the argument of Lemma 2, of S. N. Ethier, *Comm. Pure Appl. Math.* 29 (1976), 483–493, which they cite for this and for the joint continuity that Eq. 22 needs. For $f \in C^{j+2}(I)$, $\phi(t, x) = T_t f(x)$ then solves the backward equation $\partial_t \phi = L\phi$ with $\phi(0, \cdot) = f$, and its $j$-th derivative in $x$ solves

$$\partial_t \phi^{(j)} = L_j \phi^{(j)} - \lambda_j \phi^{(j)}, \qquad L_j = L + \frac{j}{2M}(1 - 2x)\frac{d}{dx}.$$

So $\psi^{(j)} = e^{\lambda_j t}\phi^{(j)}$ solves $\partial_t \psi^{(j)} = L_j \psi^{(j)}$ with $\psi^{(j)}(0, \cdot) = f^{(j)}$, and the weak maximum principle, which applies because $L_j h(x) \le 0$ wherever $h \in C^2(I)$ is maximal, even at $0$ or $1$, gives $\|\psi^{(j)}(t, \cdot)\| \le \|f^{(j)}\|$. A simple argument then extends the bound from $C^{j+2}(I)$ to $C^j(I)$.

## Depends on

- [Well-posedness of the Wright–Fisher martingale problem with mutation](../neutral-wright-fisher-martingale-problem/well-posedness-of-the-mutation-martingale-proble.md)

## Proof depends on

- [The Feller semigroup of the Wright–Fisher diffusion with mutation](../wright-fisher-semigroup-and-moment-duality/mutation-wf-feller-semigroup-via-polynomial-dual.md)

## Sources

- S. N. Ethier and M. F. Norman, "Error estimate for the diffusion approximation of the Wright–Fisher model", *Proceedings of the National Academy of Sciences USA* 74 (1977), 5096–5098, <https://doi.org/10.1073/pnas.74.11.5096>: Eqs. 19 and 20 (p. 5098), with Eqs. 14 and 15 (p. 5097) and the proof of Eqs. 19 and 20 (Eqs. 22 and 23, p. 5098); p. 5098 cites Theorem 1 of Ethier (1976), <https://doi.org/10.1002/cpa.3160290503>, for Eq. 19.
