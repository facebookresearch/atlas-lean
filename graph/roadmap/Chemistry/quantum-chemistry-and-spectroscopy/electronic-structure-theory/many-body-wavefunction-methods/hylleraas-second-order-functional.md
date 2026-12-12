# Hylleraas Variational Principle for Second-Order Energy

For a perturbed nondegenerate ground state, the Hylleraas functional is bounded below by the second-order energy over all trial functions orthogonal to the unperturbed state, with equality exactly at the first-order wave function.

Let $\mathcal{H}$ be a finite-dimensional complex inner-product space, let $H_0$ and $V$ be Hermitian operators on $\mathcal{H}$, and let $E_0$ be the lowest eigenvalue of $H_0$, assumed simple, with normalized eigenvector $\psi_0$. Put $E_1 = \langle \psi_0 | V | \psi_0 \rangle$, let $\mathcal{H}_\perp$ be the orthogonal complement of $\psi_0$, and let $R_0$ be the inverse of $H_0 - E_0$ restricted to $\mathcal{H}_\perp$. Define the first-order wave function and second-order energy

$$
\psi_1 = -R_0 (V - E_1) \psi_0 \in \mathcal{H}_\perp, \qquad E_2 = \langle \psi_0 | V | \psi_1 \rangle = -\langle \psi_0 | V R_0 V | \psi_0 \rangle ,
$$

and the Hylleraas functional on $\mathcal{H}_\perp$

$$
J[\varphi] = \langle \varphi | H_0 - E_0 | \varphi \rangle + 2 \, \mathrm{Re} \langle \varphi | V - E_1 | \psi_0 \rangle .
$$

**Theorem.** For every $\varphi \in \mathcal{H}_\perp$,

$$
J[\varphi] = E_2 + \langle \varphi - \psi_1 | H_0 - E_0 | \varphi - \psi_1 \rangle \ge E_2 ,
$$

with equality if and only if $\varphi = \psi_1$. In particular $E_2 \le 0$, and minimizing $J$ over any subspace of $\mathcal{H}_\perp$ gives an upper bound to $E_2$ whose error is the squared $(H_0 - E_0)$-norm of the best approximation error to $\psi_1$.

## Context

The Hylleraas principle turns second-order perturbation theory into a minimization problem, which is how MP2 amplitudes, explicitly correlated F12 corrections and local correlation methods are computed and bounded. It gives a rigorous upper bound on the second-order energy from any trial function.

## Depends on

None.

## Proof depends on

None.

## Expansion

On $\mathcal{H}_\perp$ the operator $K = H_0 - E_0$ is positive definite because $E_0$ is the simple lowest eigenvalue. With $g = (V - E_1)\psi_0$, which lies in $\mathcal{H}_\perp$, one has $\psi_1 = -K^{-1}g$ and $E_2 = \langle g | \psi_1 \rangle = -\langle g | K^{-1} g \rangle$, using $\langle \psi_0 | \psi_1 \rangle = 0$. Completing the square, $\langle \varphi | K \varphi \rangle + 2\,\mathrm{Re}\langle \varphi | g \rangle = \langle \varphi - \psi_1 | K | \varphi - \psi_1 \rangle - \langle \psi_1 | K \psi_1 \rangle$, and $-\langle \psi_1 | K \psi_1 \rangle = E_2$. A fully rigorous proof requires the spectral theorem to obtain positivity of $H_0 - E_0$ on the complement, invertibility of a positive-definite operator, and the completing-the-square identity in a complex inner-product space; the infinite-dimensional version needs a spectral gap and form domains.

## Sources

- [E. A. Hylleraas, Ueber den Grundterm der Zweielektronenprobleme von H-, He, Li+, Be++ usw., Z. Phys. 65 (1930) 209-225](https://doi.org/10.1007/BF01397032)
- [T. Helgaker, P. Jorgensen and J. Olsen, Molecular Electronic-Structure Theory, Wiley (2000), Sec. 14.2](https://doi.org/10.1002/9781119019572)
