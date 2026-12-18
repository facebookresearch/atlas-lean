# Artin's representability criterion for algebraic spaces

Over a locally Noetherian scheme $S$ whose local rings at finite-type points are G-rings, a set-valued contravariant functor $F$ on $(\mathrm{Sch}/S)_{\mathrm{fppf}}$ with representable diagonal satisfying Artin's axioms `[-1]` through `[5]` is an algebraic space (locally of finite presentation over $S$ by limit preservation).

Let $S$ be a locally Noetherian scheme such that for every finite-type point $s \in S$ the local ring $\mathcal{O}_{S, s}$ is a G-ring. Let $F$ be a contravariant functor from $(\mathrm{Sch}/S)_{\mathrm{fppf}}$ to $\mathrm{Set}$.

**Theorem (Artin representability for algebraic spaces).** Assume that the diagonal $\Delta \colon F \to F \times F$ is representable by algebraic spaces and that $F$ satisfies Artin's axioms for functors (`Tag 07XZ`):

1. (**Axiom `[-1]`**) the set-theoretic bound on finite-type field points;
2. (**Axiom `[0]`**) $F$ is a sheaf for the étale topology on $(\mathrm{Sch}/S)_{\mathrm{fppf}}$;
3. (**Axiom `[1]`**) $F$ is limit-preserving: for every directed inverse system of affine $S$-schemes $T = \varprojlim_i T_i$ (a filtered colimit of rings $A = \varinjlim_i A_i$), the canonical map $\varinjlim_i F(T_i) \to F(T)$ is bijective;
4. (**Axiom `[2]`**) $F$ satisfies the Rim–Schlessinger condition (RS) for pushouts along finite nilpotent thickenings;
5. (**Axiom `[3]`**) for every finite-type field $k$ over $S$ and every $x_0 \in F(\operatorname{Spec}(k))$, the tangent space $T_{x_0} F$ is a finite-dimensional $k$-vector space;
6. (**Axiom `[4]`**) every formal object of $F$ over a complete Noetherian local $S$-algebra with finite-type residue field is effective; and
7. (**Axiom `[5]`**) $F$ satisfies openness of versality.

Then $F$ is an algebraic space (`Tag 07Y1`), and since $F$ is limit-preserving it is locally of finite presentation over $S$ (`Tag 07XN`).

## Expansion

Decompose into: (1) formal predeformation functors $\mathcal{F}_{F, k, x_0}$ on Artinian local $S$-algebras and the Rim–Schlessinger condition (RS); (2) Schlessinger's criterion for existence of a versal formal object $\hat{\xi} \in \widehat{F}(R)$ over a complete Noetherian local ring $R$; (3) Artin's approximation theorem over G-rings (Néron–Popescu desingularization) algebraizing $\hat{\xi}$ to an element over an étale neighborhood $U \to S$ of finite type; (4) deduction of smoothness of $U \to F$ via openness of versality; and (5) slicing a smooth presentation of a sheaf with representable diagonal to produce a surjective étale presentation and applying the étale-local bootstrap.

## Depends on

- [Algebraic space as an fppf sheaf with étale presentation](algebraic-space-fppf-sheaf-definition.md)
- [Étale-local representability bootstrap for algebraic spaces](etale-local-representability-bootstrap-for-algebraic-spaces.md)

## Proof depends on

- [Algebraic space as an fppf sheaf with étale presentation](algebraic-space-fppf-sheaf-definition.md)
- [Étale-local representability bootstrap for algebraic spaces](etale-local-representability-bootstrap-for-algebraic-spaces.md)
- [Characterizations of representable diagonals for sheaves on schemes](representable-diagonal-equivalences-for-sheaves.md)
- [Finite-type points in locally closed subsets](finite-type-points-in-locally-closed-subsets.md)
- [Smooth chart through a finite-type point](smooth-presentation-through-a-finite-type-point.md)
- [Surjectivity testing on affine schemes locally of finite presentation](surjectivity-testing-on-finitely-presented-affine-schemes.md)
- [Algebraic-space recognition from a smooth surjection](algebraic-space-recognition-from-a-smooth-surjection.md)

## Sources

- The Stacks Project (commit `a04446e57ec1`), Proposition ([Tag 07Y1](https://stacks.math.columbia.edu/tag/07Y1)), Section ([Tag 07XZ](https://stacks.math.columbia.edu/tag/07XZ)), and Lemma ([Tag 07XN](https://stacks.math.columbia.edu/tag/07XN)).
- M. Artin, *Algebraization of formal moduli: I*, in *Global Analysis (Papers in Honor of K. Kodaira)*, Univ. Tokyo Press, 1969, Theorem 3.4, pp. 21–71.
- M. Artin, [*Versal deformations and algebraic stacks*](https://doi.org/10.1007/BF01390174), Invent. Math. 27 (1974), 165–189.
