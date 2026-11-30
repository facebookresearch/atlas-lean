# Period matrices of principally polarized complex abelian varieties

Let $B$ be an [abelian variety](../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension $g \ge 1$ over $\mathbb{C}$ with
a principal [polarization](../polarization.md) $\lambda$. For $\tau$ in the
[Siegel upper half space](siegel-upper-half-space.md) $\mathfrak{S}_g$, the complex torus
$\mathbb{C}^g / (\mathbb{Z}^g + \tau \mathbb{Z}^g)$ carries the principal polarization whose Riemann
form is the hermitian form $H_\tau(z, w) = {}^t z \, (\operatorname{Im} \tau)^{-1} \, \bar w$; its
imaginary part takes the value ${}^t a \, b$ at $(\tau a, b)$ and vanishes on $\mathbb{Z}^g \times
\mathbb{Z}^g$ and on $\tau \mathbb{Z}^g \times \tau \mathbb{Z}^g$. Then:

1. there is $\tau$ in [Siegel's fundamental domain](siegel-upper-half-space.md) $\mathfrak{F}_g$ and
   an isomorphism of principally polarized complex abelian varieties $(B(\mathbb{C}), \lambda) \cong
   \mathbb{C}^g / (\mathbb{Z}^g + \tau \mathbb{Z}^g)$;
2. two points $\tau, \tau' \in \mathfrak{S}_g$ give isomorphic principally polarized complex abelian
   varieties if and only if $\tau' = \gamma \cdot \tau$ for some $\gamma \in
   \operatorname{Sp}_{2g}(\mathbb{Z})$;
3. hence $\det(\operatorname{Im} \tau)$ is the same for every $\tau \in \mathfrak{F}_g$ as in 1: by
   condition S. 1 of $\mathfrak{F}_g$, applied to $\tau$ and to $\tau'$, two such points satisfy
   $\det(\operatorname{Im} \tau') \le \det(\operatorname{Im} \tau) \le \det(\operatorname{Im}
   \tau')$.

Such a $\tau$ is a *period matrix* of $(B, \lambda)$ in $\mathfrak{F}_g$. Under the isomorphism of
item 1, a symmetric line bundle defining $\lambda$ is $\mathcal{O}(\Theta_\tau + [z_0])$ for some
$z_0 \in \mathbb{C}^g$, where $\Theta_\tau$ is the divisor of zeros of the
[Riemann theta function](riemann-theta-functions.md) $z \mapsto \theta(\tau, z)$ (Pazuki, §2.3.4,
p. 30). For an abelian variety $A$ over a number field $K$ and an embedding $\sigma \colon K \to
\mathbb{C}$, Pazuki writes $\tau_\sigma$ for a period matrix in $\mathfrak{F}_g$ of the complex
abelian variety $A_\sigma$, and $\frac{1}{[K : \mathbb{Q}]} \sum_\sigma \log
\det(\operatorname{Im} \tau_\sigma)$ for the period term of his comparison; by item 3 it does not
depend on the choices, and it does not change when $K$ is replaced by a finite extension, as each
embedding of $K$ extends to $[K' : K]$ embeddings of $K'$ with the same complex abelian variety.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the complex uniformization $B(\mathbb{C}) \cong V / \Lambda$ of a complex abelian variety, and the
  Riemann form of a polarization, a positive definite hermitian form on $V$ whose imaginary part is
  integral on $\Lambda$;
- the symplectic normal form of the lattice for a principal polarization, which gives $\tau \in
  \mathfrak{S}_g$ with $\Lambda = \mathbb{Z}^g + \tau \mathbb{Z}^g$ (Birkenhake–Lange, p. 213, as
  cited by Pazuki, p. 30), and item 2, the description of the isomorphism classes of principally
  polarized complex abelian varieties as $\operatorname{Sp}_{2g}(\mathbb{Z}) \backslash
  \mathfrak{S}_g$;
- Siegel's theorem that every orbit of $\operatorname{Sp}_{2g}(\mathbb{Z})$ in $\mathfrak{S}_g$
  meets $\mathfrak{F}_g$ (Igusa, Chapter V, §4, as cited by Pazuki, p. 25);
- the description of the line bundles defining the polarization through the Riemann theta function
  (Birkenhake–Lange, p. 213, as cited by Pazuki, p. 30).

## Depends on

- [Siegel upper half space and Siegel's fundamental domain](siegel-upper-half-space.md), for
  $\mathfrak{S}_g$, the action of $\operatorname{Sp}_{2g}(\mathbb{Z})$ and $\mathfrak{F}_g$
- [Abelian scheme](../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over $\mathbb{C}$
- [Polarization](../polarization.md), for principal polarizations

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: Theorem 1.1, p. 21 (the period matrices $\tau_\sigma \in
  \mathfrak{F}_g$); §2.1, p. 25 ($\mathfrak{F}_g$); §2.3.4, p. 30 (the identification of $A(\mathbb{C})$
  and $L_{\mathbb{C}}$ with $\mathbb{C}^g / (\mathbb{Z}^g + \tau \mathbb{Z}^g)$ and
  $\mathcal{O}(\Theta_\tau + [z_0])$); the numbering agrees with arXiv:0907.1458v2.
- C. Birkenhake and H. Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Springer,
  2004, p. 213, as cited by Pazuki, p. 30.
- J.-I. Igusa, *Theta functions*, Grundlehren 194, Springer, 1972, Chapter V, §4, as cited by
  Pazuki, p. 25.
