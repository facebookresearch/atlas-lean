# The norm of Mumford's isomorphism

Let $g \ge 1$. Over $\mathcal{M}_{g, \mathbb{C}}$, where $\mathcal{O}(\Delta)$ is trivial, give
$\det p_* K$ the metric of the hermitian product $(\alpha \mid \beta) = \frac{i}{2} \int_{C(\mathbb{C})}
\alpha \wedge \overline{\beta}$ and $\langle K, K \rangle$ the metric of Deligne's pairing, $K$ carrying
its Arakelov metric. Then the isomorphism of [Mumford's isomorphism](mumford-isomorphism.md) multiplies
norms by $(2\pi)^{-4g} e^{\delta}$, where $\delta(C)$ is Faltings' invariant: for an invertible
sheaf $L$ of degree $g - 1$ on $C$, the canonical isomorphism $u(L) \colon \det R\Gamma(C, L) \to
\mathcal{O}_{J_{g-1}}(-\Theta)_l$, with $l$ the class of $L$ in the Jacobian $J_{g-1}$ of invertible
sheaves of degree $g - 1$ and $\Theta$ its theta divisor, has norm $e^{\delta(C)/8}$, independent of $L$.

## Depends on

- [Mumford's isomorphism](mumford-isomorphism.md)

## Proof depends on

- [Mumford's isomorphism](mumford-isomorphism.md)
- [The key formula and the norm of its trivialization](key-formula.md), applied to the Jacobian
  $J = \operatorname{Pic}^{g-1}$ with its theta divisor

The other inputs are listed under Expansion.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the stack of curves with a theta characteristic, finite and flat of degree $2^{2g}$ over
  $\mathcal{M}_g$, and the reduction to an isomorphism on it (§2.2, p. 494);
- Lemma 2.2.3: $H^0(\mathcal{M}_{g, \mathbb{C}}, \mathbb{G}_m) = \mathbb{C}^\times$ and
  $H^0(\mathcal{M}_g, \mathbb{G}_m) = \{-1, +1\}$ (p. 494);
- the isometries (2.3.2)–(2.3.6) built from a square root $L$ of $\omega_C$, with the norm
  $e^{\delta(C)/8}$ of (2.3.5) (pp. 495–496);
- the isometry $\omega_J \cong \det p_* \omega_C$ (p. 496), which with the key formula gives (2.3.9)
  (p. 496).

## Sources

- L. Moret-Bailly, *La formule de Noether pour les surfaces arithmétiques*, Invent. Math. 98 (1989), 491–498, <https://doi.org/10.1007/BF01393833>, Théorème 2.2 and its proof, pp. 493–496. Moret-Bailly notes that Faltings found
  the result up to a constant depending only on the genus.
