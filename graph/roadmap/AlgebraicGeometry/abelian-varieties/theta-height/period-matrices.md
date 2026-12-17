# Period matrices of principally polarized complex abelian varieties

Let $B$ be an [abelian variety](../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) of dimension $g \ge 1$ over $\mathbb{C}$ with
a principal [polarization](../polarization.md) $\lambda$. Let $\mathfrak{S}_g$ be the Siegel upper
half space, the set of symmetric $g \times g$ complex matrices $\tau$ whose imaginary part
$\operatorname{Im} \tau$ is positive definite, on which the group $\operatorname{Sp}_{2g}(\mathbb{Z})$
of integral $2g \times 2g$ matrices $\gamma$ with ${}^t\gamma J \gamma = J$, $J = \begin{pmatrix} 0
& 1_g \\ -1_g & 0 \end{pmatrix}$, acts by $\gamma \cdot \tau = (\alpha \tau + \beta)(\kappa \tau +
\mu)^{-1}$, with $\alpha, \beta, \kappa, \mu$ the $g \times g$ blocks of $\gamma$; and let
$\mathfrak{F}_g \subseteq \mathfrak{S}_g$ be Siegel's fundamental domain, the set of $\tau \in
\mathfrak{S}_g$ satisfying Pazuki's conditions S. 1–S. 3 (§2.1, p. 25), of which S. 1 reads
$\det(\operatorname{Im}(\gamma \cdot \tau)) \le \det(\operatorname{Im} \tau)$ for every $\gamma \in
\operatorname{Sp}_{2g}(\mathbb{Z})$. For $\tau \in \mathfrak{S}_g$, the complex torus
$\mathbb{C}^g / (\mathbb{Z}^g + \tau \mathbb{Z}^g)$ carries the principal polarization whose Riemann
form is the hermitian form $H_\tau(z, w) = {}^t z \, (\operatorname{Im} \tau)^{-1} \, \bar w$; its
imaginary part takes the value ${}^t a \, b$ at $(\tau a, b)$ and vanishes on $\mathbb{Z}^g \times
\mathbb{Z}^g$ and on $\tau \mathbb{Z}^g \times \tau \mathbb{Z}^g$. Then:

1. there is $\tau \in \mathfrak{S}_g$ and an isomorphism of principally polarized complex abelian
   varieties $(B(\mathbb{C}), \lambda) \cong \mathbb{C}^g / (\mathbb{Z}^g + \tau \mathbb{Z}^g)$;
2. two points $\tau, \tau' \in \mathfrak{S}_g$ give isomorphic principally polarized complex abelian
   varieties if and only if $\tau' = \gamma \cdot \tau$ for some $\gamma \in
   \operatorname{Sp}_{2g}(\mathbb{Z})$;
3. hence $\det(\operatorname{Im} \tau)$ is the same for all $\tau \in \mathfrak{F}_g$ with such an
   isomorphism: by item 2 two such points lie in one orbit, and by condition S. 1, applied to $\tau$
   and to $\tau'$, they satisfy $\det(\operatorname{Im} \tau') \le \det(\operatorname{Im} \tau) \le
   \det(\operatorname{Im} \tau')$.

A point $\tau \in \mathfrak{F}_g$ with such an isomorphism is a *period matrix* of $(B, \lambda)$ in
$\mathfrak{F}_g$. Under the isomorphism of item 1, a symmetric line bundle defining $\lambda$ is
$\mathcal{O}(\Theta_\tau + [z_0])$ for some $z_0 \in \mathbb{C}^g$, where $\Theta_\tau$ is the
divisor of zeros of the
[Riemann theta function](../../algebraic-curves/javanpeykar-s-bound-for-belyi-curves/riemann-theta.md)
$z \mapsto \vartheta(z; \tau)$ (Pazuki, §2.3.4, p. 30). For an abelian variety $A$ over a number
field $K$ and an embedding $\sigma \colon K \to \mathbb{C}$, Pazuki writes $\tau_\sigma$ for a period
matrix in $\mathfrak{F}_g$ of the complex abelian variety $A_\sigma$, and $\frac{1}{[K : \mathbb{Q}]}
\sum_\sigma \log \det(\operatorname{Im} \tau_\sigma)$ for the period term of his comparison; by
item 3 it does not depend on the choices, and it does not change when $K$ is replaced by a finite
extension, as each embedding of $K$ extends to $[K' : K]$ embeddings of $K'$ with the same complex
abelian variety.

## Expansion

- Establish the complex Lie group uniformization $B(\mathbb C)\cong V/\Lambda$ for a complex abelian variety. Identify the algebraic polarization with its positive definite Hermitian form on $V$, and identify principality with unimodularity of its integral imaginary part.
- Identify algebraic isomorphisms of principally polarized complex abelian varieties with isomorphisms of their polarized analytic tori. Together with the symplectic lattice normal form and the orbit criterion, this gives the classification in items 1 and 2.
- Prove that every $\operatorname{Sp}_{2g}(\mathbb Z)$-orbit in $\mathfrak S_g$ meets the domain specified by Pazuki’s S. 1–S. 3. Combined with the classification, this gives a representative in $\mathfrak F_g$ for each principally polarized complex abelian variety.
- Prove that the divisor of the Riemann theta function on the normalized torus induces its standard principal polarization, and that every symmetric line bundle inducing that polarization is isomorphic to the line bundle of a translate of that divisor.

## Depends on


- [Riemann Theta](../../algebraic-curves/javanpeykar-s-bound-for-belyi-curves/riemann-theta.md),
  for the Riemann theta function and the divisor $\Theta_\tau$
- [Abelian scheme](../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian varieties over $\mathbb{C}$
- [Polarization](../polarization.md), for principal polarizations
- [Analytic polarization of a complex torus](analytic-polarization-of-a-torus.md)
- [Period Lattice](../../../Analysis/complex-analysis/several-complex-variables/period-lattices-in-complex-vector-spaces/period-lattice.md)

## Proof depends on

- [Symplectic normal form of a principal period lattice](symplectic-period-normal-form.md)
- [Symplectic orbit criterion for normalized polarized tori](symplectic-orbit-criterion.md)
- [The Riemann form of a principal polarization in period coordinates](../gaudron-r-mond-isogeny-estimate/autissier-matrix-lemma-proof/riemann-form-in-period-coordinates.md)

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: Theorem 1.1, p. 21 (the period matrices $\tau_\sigma \in
  \mathfrak{F}_g$); §2.1, pp. 24–25 ($\mathfrak{S}_g$, the action of
  $\operatorname{Sp}_{2g}(\mathbb{Z})$ and $\mathfrak{F}_g$ with S. 1–S. 3); §2.3.4, p. 30 (the
  identification of $A(\mathbb{C})$ and $L_{\mathbb{C}}$ with $\mathbb{C}^g / (\mathbb{Z}^g + \tau
  \mathbb{Z}^g)$, $\tau \in \mathfrak{S}_g$, and $\mathcal{O}(\Theta_\tau + [z_0])$); the numbering
  agrees with arXiv:0907.1458v2. (not read; unverified)
- G. van der Geer, *Siegel Modular Forms and Their Applications*, in *The 1-2-3 of Modular Forms*,
  Universitext, Springer, 2008, arXiv:math/0605346: §10, pp. 20–21 of arXiv:math/0605346v2, the
  normalization of a principally polarized complex torus by a symplectic basis of its lattice,
  which gives $\tau \in \mathfrak{S}_g$ (item 1), the change of basis by
  $\operatorname{Sp}_{2g}(\mathbb{Z})$, and Proposition 10.2, the bijection between the isomorphism
  classes of principally polarized abelian varieties of dimension $g$ and
  $\operatorname{Sp}_{2g}(\mathbb{Z}) \backslash \mathfrak{S}_g$ (item 2).
- K. Hulek and G. K. Sankaran, *The geometry of Siegel modular varieties*, arXiv:math/9810153:
  §I.1, pp. 4–6 of arXiv:math/9810153v2, the period matrix $\Omega_\tau$ and the Riemann form
  $H(x, y) = x \operatorname{Im}(\tau)^{-1} \, {}^t\bar y$ on row vectors, with the surjection of
  the Siegel space onto the isomorphism classes of polarized abelian varieties of a given type
  (item 1), and $\operatorname{Sp}_{2g}(\mathbb{Z}) \backslash \mathfrak{S}_g$ as the space of
  isomorphism classes of principally polarized abelian varieties (item 2).
