# Local nilpotence of a sum of two fiber-type derivations

Let $k$ be algebraically closed of characteristic zero. Let $A$ be a finitely generated normal $k$-domain with an effective action of an algebraic torus $T$. Write $M$ for the character lattice of $T$ and $A=\bigoplus_{m\in M}A_m$ for the corresponding weight decomposition. Effectiveness means that the weights with $A_m\ne0$ generate $M$ as a group. Let $\omega\subseteq M\otimes_{\mathbb Z}\mathbb Q$ be the cone spanned by these weights, and set $\omega_M=\omega\cap M$.

Let $D_1,D_2:A\to A$ be nonzero locally nilpotent $k$-derivations. For each $i$, assume that $D_i$ is homogeneous of degree $e_i\in M$, so $D_i(A_m)\subseteq A_{m+e_i}$, and is of **fiber type**: its extension to $\operatorname{Frac}(A)$ kills the invariant subfield $\operatorname{Frac}(A)^T$. Then

$$
D_1+D_2\text{ is locally nilpotent on }A
\quad\Longleftrightarrow\quad e_1+e_2\notin\omega_M.
$$

Local nilpotence means that for each $a\in A$ some positive iterate kills $a$; the exponent may depend on $a$. The cone test adds the degrees of the two given derivations. It does not require their sum to be homogeneous.

## Depends on

- [Finitely generated cone](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/fg-cone.md) describes nonnegative spans in real coordinates; the weight cone here uses rational coefficients and the test uses all its lattice points, not just the occurring weights (§2, p. 3).
- [A relative derivation with values in a semimodule](../../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/differentials-and-infinitesimal-lifting/derivations-and-square-zero-lifts/relative-derivation.md) gives the $k$-derivations $A\to A$, as the case of base $k$ and values in $A$.
- [Local nilpotence of a derivation](../../../../RingTheory/algebras-and-differentials/kahler-differentials-and-derivations/iterated-derivations-and-the-leibniz-rule/locally-nilpotent-derivations-and-slices/local-nilpotence.md) gives the notion assumed of $D_1$ and $D_2$ and concluded for $D_1+D_2$.
- [Finitely generated algebra](../../../../RingTheory/algebras-and-differentials/generators-and-presentations-of-algebras/finitely-generated-algebra.md), [Domain](../../../rings-and-fields/domain.md) and [Normal domain](../../../../RingTheory/integral-extensions/krull-cohen-seidenberg-theory/normal-domain.md) give the hypotheses on $A$.
- [Fraction classes of an integral domain form a field](../../../rings-and-fields/integral-domains-and-fields-of-fractions/fraction-classes-form-a-field.md) gives $\operatorname{Frac}(A)$, and [Fixed subfield of a monoid action](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md) gives the invariant subfield $\operatorname{Frac}(A)^T$.

## Proof depends on

- Liendo’s classification, recalled as Theorem 1 (p. 4), describes each fiber-type summand on lattice characters by a shift $e_i$, multiplication by the pairing with a primitive ray generator $\rho_i$ of the dual cone, and an invariant coefficient; [Weighted derivation of a basis term](../weighted-derivation-single.md) gives the unshifted weight multiplier used in this root description (§3, p. 4).
- For sufficiency, §5 (p. 6) uses commutation for a common ray (Lemma 2, p. 5) and, for different rays, induction on the weight paired with a ray on which the other shift is zero.
- For necessity, §5 (pp. 6–9) treats rank one directly, invokes Kotenkova’s rank-two analysis and studies the iterated action in weight planes for higher rank, using a nonzero eigenvalue in the parallel-line case.

## Expansion

Formalize the equivalence for two nonzero homogeneous derivations of fiber type, keeping the grading on the summands separate from local nilpotence of the sum.

## Related results

- [Homogeneous locally nilpotent derivations of toric semigroup algebras](../homogeneous-locally-nilpotent-derivations-of-toric-semigroup-algebras.md) classifies individual derivations in the toric case; it does not impose the cone test for the sum.

## Sources

- Elena Romaskevich, [*Sums and commutators of homogeneous locally nilpotent derivations of fiber type*](https://doi.org/10.1016/j.jpaa.2013.06.014), *J. Pure Appl. Algebra* **218** (2014), no. 3, 448–455. The version read is [arXiv:1211.2752v1](https://arxiv.org/pdf/1211.2752v1), titled *On sums of homogeneous locally nilpotent derivations*: field convention p. 1; local nilpotence and grading, §§1–2, pp. 2–3; fiber type, roots and Liendo’s classification, §3, pp. 3–4; Theorem 2, §5, p. 5, and proof pp. 6–9.
