# Skorobogatov's bielliptic surface construction

Skorobogatov's bielliptic surface is a smooth projective quotient $X = (C \times E)/(\mathbb{Z}/2\mathbb{Z})$ over $\mathbb{Q}$ of a product of two genus-$1$ curves by a fixed-point-free involution, carrying a canonical finite étale $(\mathbb{Z}/2\mathbb{Z})$-torsor $C \times E \to X$ and an elliptic fibration $X \to C/\sigma \cong \mathbb{P}^1_{\mathbb{Q}}$.

**Definition (Skorobogatov's bielliptic surface).** Let $E$ be a smooth projective elliptic curve over $\mathbb{Q}$ equipped with a rational $2$-torsion point $P_0 \in E(\mathbb{Q})[2] \setminus \{O\}$ (so translation $\tau(Q) = Q + P_0$ is a fixed-point-free involution on $E$), and let $C$ be a smooth projective curve of genus $1$ over $\mathbb{Q}$ equipped with a hyperelliptic involution $\sigma$ such that $C / \langle \sigma \rangle \cong \mathbb{P}^1_{\mathbb{Q}}$ (explicitly, $C$ is the smooth projective model of $w^2 = p(t)$ for a separable quartic $p(t) \in \mathbb{Q}[t]$, with $\sigma(t, w) = (t, -w)$). The diagonal involution $\iota = \sigma \times \tau$ acts freely on $C \times_{\mathbb{Q}} E$, so the quotient

$$
X := (C \times_{\mathbb{Q}} E) / \langle \sigma \times \tau \rangle
$$

is a smooth projective **bielliptic surface** over $\mathbb{Q}$ equipped with:

1. a finite étale $(\mathbb{Z}/2\mathbb{Z})$-torsor $f \colon C \times_{\mathbb{Q}} E \to X$;
2. a morphism $\pi \colon X \to C/\langle \sigma \rangle \cong \mathbb{P}^1_{\mathbb{Q}}$ whose smooth fibers are isomorphic to $E$ and whose four singular fibers over the branch locus $\{p(t) = 0\}$ are double fibers $2(E/\langle \tau \rangle)$;
3. a morphism $X \to E/\langle \tau \rangle$ making $X$ a bielliptic (hyperelliptic) surface of Kodaira dimension $0$.

Concretely, taking $E \subset \mathbb{P}^3$ as the smooth intersection $y_1^2 = x^2 + z_0^2$, $y_2^2 = x^2 + 2 z_0^2$ with $\tau(x : y_1 : y_2 : z_0) = (x : -y_1 : -y_2 : z_0)$ and $C \colon w^2 = p(t)$ gives an affine model $y^2 = p(t)(x^2 + 1)$, $z^2 = p(t)(x^2 + 2)$ (with invariants $y = w y_1$, $z = w y_2$; Skorobogatov 1999 selects an explicit quartic $p(t)$ over $\mathbb{Q}$ with $X(\mathbb{A}_{\mathbb{Q}}) \ne \emptyset$ and every twisted $2$-cover $C^d \times E^d$ failing to have rational points).

## Remarks

Although Skorobogatov's surface has no $\mathbb{Q}$-rational points, Colliot-Thélène asked whether it admits a zero-cycle of degree $1$, which is recorded on [Colliot-Thélène's question on odd-degree points of Skorobogatov's surface](../../zero-cycles-on-bielliptic-surfaces/skorobogatov-surface-odd-degree-point.md).

## Depends on

- [Torsors and first cohomology](../../../../AlgebraicGeometry/grothendieck-topologies/etale-fundamental-group/torsors-and-first-etale-cohomology/torsors-and-first-cohomology.md)

## Proof depends on

- [Torsors and first cohomology](../../../../AlgebraicGeometry/grothendieck-topologies/etale-fundamental-group/torsors-and-first-etale-cohomology/torsors-and-first-cohomology.md)

## Sources

- Alexei N. Skorobogatov, *Beyond the Manin obstruction*, Inventiones Mathematicae 135 (1999), no. 2, 399–424, §2–§3, <https://doi.org/10.1007/s002220050291>.
- Alexei N. Skorobogatov, *Torsors and Rational Points*, Cambridge Tracts in Mathematics 144, Cambridge University Press, 2001, §8.1, <https://doi.org/10.1017/CBO9780511549588>.
