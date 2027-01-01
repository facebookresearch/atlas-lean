# Extension of the rank-one key formula to semistable models

For integers $g,d \ge 1$, a datum of **type $(g,d)$** consists of a locally noetherian scheme $S$,
a semistable group scheme $f \colon A \to S$ of constant relative dimension $g$ and a relatively
ample symmetric cubist line bundle $L$ on $A$, subject to the conditions below. Here $A$ is smooth,
separated, commutative and of finite type over $S$; the identity component of each fibre is an
extension of an abelian variety by a torus. The cubist structure is a permutation-invariant
trivialization of the [cube bundle](../pazuki-comparison/cube-bundle-of-a-line-bundle.md) satisfying
the two-cocycle identity in each pair of variables. Symmetry means that $L \cong [-1]^*L$ by an
isomorphism preserving this structure, where $[-1]$ is inversion on $A$.

- The largest open $U \subseteq S$ over which $A$ is an abelian scheme is schematically dense in
  $S$, and $S$ is normal at every point outside $U$.
- For $N=L$ or $L^{\otimes 2}$, put $N_U=N|_{A_U}$. Write $K(N)$ for the schematic closure in
  $A$ of the kernel of the homomorphism $A_U \to A_U^\vee$ sending $x$ to the class of
  $t_x^*N_U \otimes N_U^{-1}$, with $t_x$ translation by $x$. Require $K(L^{\otimes 2})$ to be
  finite over $S$.
- The locally free direct image $f_*L$ has constant rank $d$.

For the zero section $e \colon S \to A$ and the sheaf $\Omega^1_{A/S}$ of relative differentials,
put

$$
\omega_{A/S}=\bigwedge^g e^*\Omega^1_{A/S}, \qquad
\delta(A,L)=(\det f_*L)^{\otimes 2}\otimes \omega_{A/S}^{\otimes d}.
$$

Fix $g$ and a positive integer $m$ together with a rule $\sigma^{\mathrm{ab}}$ that trivializes
$\delta(A,L)^{\otimes m}$ for all data of type $(g,1)$ with $A$ an abelian scheme, compatibly
with arbitrary base change. For every datum of type $(g,1)$, the trivialization
$\sigma^{\mathrm{ab}}(A_U,L|_{A_U})$ extends uniquely to a trivialization of
$\delta(A,L)^{\otimes m}$ on $S$.

## Depends on

- [Locally Noetherian schemes](../../../schemes-and-morphisms/schemes-affine-schemes-and-stalks/locally-noetherian-schemes/statement.md)
- [Group schemes over a base](../../flatness-and-etaleness-criteria-steps/group-schemes-over-a-base.md)
- [Smooth group schemes](../../flatness-and-etaleness-criteria-steps/is-smooth.md)
- [Separated group schemes](../../flatness-and-etaleness-criteria-steps/is-separated.md)
- [Abelian scheme](../../abelian-schemes/abelian-scheme.md)
- [Dual abelian scheme](../../abelian-schemes/dual-abelian-scheme.md), for $A_U^\vee$
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md), for the homomorphism defined by a line bundle
- [The cube bundle of a line bundle](../pazuki-comparison/cube-bundle-of-a-line-bundle.md)

## Proof depends on

- [Localization at a height-one prime is a DVR](../../../../RingTheory/valuation-rings/discrete-valuation-rings-at-height-one-primes/is-discrete-valuation-ring-of-height-eq.md), for the reduction at codimension-one points outside $U$
- [Moduli of principally polarized abelian varieties and their compactifications](../../moduli-and-compactifications/moduli-of-principally-polarized-abelian-varieties.md), for the moduli stack and the degeneration data

## Expansion

State and link local freeness and base change for $f_*L$ (VI, Theorem 3.5 and Corollary 3.5.3),
the extension in characteristic zero (VIII, §4), and the lifting of the identity component and
its generic principal polarization over a complete discrete valuation ring to a regular base of
dimension two (Appendix 1, Proposition 2.3). Include the change of model and extension of the
cubist bundle after finite base change used in Appendix 1, §2.4.

## Sources

- L. Moret-Bailly, *Pinceaux de variétés abéliennes*, Astérisque 129 (1985),
  <https://www.numdam.org/item/AST_1985__129__1_0/>: Appendix 1, §2.0 and Theorem 2.1, p. 250,
  with §§2.2–2.6, pp. 251–254; VIII, §1.0, (1.0.1)–(1.0.2) and (1.0.4)–(1.0.5), pp. 187–188,
  §1.2, p. 190, Theorem 3.2, p. 196, and §4, pp. 201–203. For the conventions and direct image:
  I, Definition 2.4.5, p. 19, and (4.1)–(4.2), pp. 25–26; II, Definitions 1.2.4 and 1.2.7,
  pp. 46–47; IV, Theorem 2.4 (i), pp. 88–89; VI, §3.0, pp. 140–141, Theorem 3.5 and
  Corollary 3.5.3, pp. 143–144.
