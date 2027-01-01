# Theta Nullwerte of the theta embedding

Let $A$ be an [abelian variety](../../abelian-schemes/abelian-scheme.md) of dimension $g$ over
$\mathbb{C}$, $L$ an ample line bundle on $A$ that is
[symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md), is rigidified
at the origin and defines a principal [polarization](../../rigidity-line-bundles-and-duality/polarization.md), $r > 0$ an even
integer, and $\Theta \colon A \to \mathbb{P}_{\mathbb{C}}^{r^{2g} - 1}$ a
[theta embedding of level $r$](theta-embedding.md). Let $\tau$ be a point of the
[Siegel upper half space](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/upper-half-space.md)
$\mathfrak{S}_g$ such that $A(\mathbb{C}) \cong \mathbb{C}^g / (\mathbb{Z}^g + \tau
\mathbb{Z}^g)$ as principally polarized complex abelian varieties, as for
[period matrices](../period-matrices.md). Then, for a suitable choice of theta coordinates, that is
up to the action of the group $G$ of
[the ambiguity of the theta embedding](ambiguity-of-the-theta-embedding.md), the point $\Theta(0)$
has as projective coordinates the $r^{2g}$ theta constants

$$\theta_{(m_1, m_2)}(\tau, 0), \qquad m_1, m_2 \in \Bigl\{0, \frac{1}{r}, \dots, \frac{r -
1}{r}\Bigr\}^g,$$

values at $z = 0$ of the
[theta functions with characteristics](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-char.md)
$\theta_{(m_1, m_2)}(\tau, z) = \sum_{n \in \mathbb{Z}^g} \exp\bigl(i\pi \, {}^t(n + m_1) \tau (n +
m_1) + 2 i \pi \, {}^t(n + m_1)(z + m_2)\bigr)$. These theta constants do not all vanish. If $A$ is
the base change of an abelian variety over $\overline{\mathbb{Q}}$ along an embedding
$\overline{\mathbb{Q}} \to \mathbb{C}$, the quotients of these theta constants are algebraic
numbers.

## Expansion

The [lower bound for half-integer characteristics](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/one-le-half-char-max.md) gives non-vanishing in positive dimension because $0$ and $1/2$ both belong to the level-$r$ index set when $r$ is even. In dimension zero the defining sum is $1$.

The remaining steps are to identify $L$ with $\mathcal{O}(\Theta_\tau+[z_0])$ for some $z_0\in\mathbb{C}^g$, where $[z_0]$ is its class in the period torus and $\Theta_\tau$ is the zero divisor of the
[Riemann theta function](../../../algebraic-curves/javanpeykar-s-bound-for-belyi-curves/arakelov-invariants/riemann-theta.md)
(Birkenhake–Lange, p. 213, as cited by Pazuki); to describe the sections of both $\mathcal{O}(\Theta_\tau)$ and $\mathcal{O}(r^2\Theta_\tau)$ in terms of theta functions and compare the resulting coordinates of $\Theta(0)$ with the level-$r$ theta coordinates up to $G$ (Pazuki, §2.3.4, p. 10); and to establish that the ratio of any theta constant to a nonzero one is algebraic when $A$ descends to $\overline{\mathbb{Q}}$ (Igusa, p. 170, as cited by Pazuki).

## Depends on

- [Theta embedding of level r](theta-embedding.md)
- [The theta embedding is determined up to a finite group](ambiguity-of-the-theta-embedding.md)
- [The Siegel upper half space](../../../../NumberTheory/modular-forms-q-series/modular-forms/modular-group-slash-action-and-q-expansions/modular-group-and-congruence-subgroups/upper-half-space.md)
- [Period matrices of principally polarized complex abelian varieties](../period-matrices.md)
- [The theta function with characteristic](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/riemann-theta-char.md)

## Proof depends on

- [Lower bound for the theta constants with half-integral characteristics](../../../../NumberTheory/modular-forms-q-series/theta-q-series-partitions/jacobi-theta-functions/one-le-half-char-max.md)

## Sources


- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), read in
  arXiv:0907.1458v2, <https://arxiv.org/pdf/0907.1458v2>: §2.3.4, pp. 9–10 (the identification of
  $A(\mathbb{C})$, the Theta Nullwerte, their non-vanishing and algebraicity, and the coordinates
  of $\Theta(0)$). The published version was not read, and the numbering of §2.3 (Lemma 2.4,
  Proposition 2.5) was not compared with it.
- C. Birkenhake and H. Lange, *Complex Abelian Varieties*, 2nd ed., Grundlehren 302, Springer,
  2004, p. 213, as cited by Pazuki.
- J.-I. Igusa, *Theta functions*, Grundlehren 194, Springer, 1972, pp. 168 and 170, as cited by
  Pazuki.
- F. Pazuki, Theta height and Faltings height, Bull. Soc. Math. France 140 (2012), arXiv:0907.1458v2, §5.2, proof of Proposition 5.5(i), p. 19 (non-vanishing via half-integer characteristics).

