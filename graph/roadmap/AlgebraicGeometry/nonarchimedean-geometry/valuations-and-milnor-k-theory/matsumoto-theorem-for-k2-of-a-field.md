# Matsumoto's theorem identifying $K_2^M(F)$ with $K_2(F)$

For every field $F$, the Steinberg symbol homomorphism from Milnor $K_2^M(F)$ to algebraic $K_2(F) = \ker(\operatorname{St}(F) \to \operatorname{E}(F)) = H_2(\operatorname{SL}(F), \mathbb{Z})$ is an isomorphism.

Let $F$ be a field, let $\operatorname{E}(F) = \varinjlim_{m} \operatorname{SL}_m(F)$ be the infinite elementary (special linear) group over $F$, and let $\operatorname{St}(F)$ be its Steinberg group, the universal central extension of $\operatorname{E}(F)$, so that Milnor's algebraic $K_2$-group is $K_2(F) = \ker(\operatorname{St}(F) \to \operatorname{E}(F)) \cong H_2(\operatorname{E}(F), \mathbb{Z})$.

**Theorem (Matsumoto).** Sending a pair $(a, b) \in F^\times \times F^\times$ to the Steinberg commutator symbol $[h_{12}(a), h_{13}(b)] \in K_2(F)$ factors through $K_2^M(F)$ and induces a canonical isomorphism of abelian groups:

$$K_2^M(F) \xrightarrow{\;\sim\;} K_2(F).$$

Consequently, $K_2(F)$ has the explicit presentation with generators $\{a, b\}$ ($a, b \in F^\times$) subject solely to bilinearity and the Steinberg relations $\{a, 1 - a\} = 0$ ($a \neq 0, 1$).

## Depends on

- [Milnor $K$-groups of a field](milnor-k-groups-of-a-field.md)

## Proof depends on

- [Milnor $K$-groups of a field](milnor-k-groups-of-a-field.md)
- [Steinberg symbol identities and graded-commutativity of $K_*^M(F)$](steinberg-symbol-identities-in-milnor-k-theory.md)

## Sources

- Hideya Matsumoto, *Sur les sous-groupes arithmétiques des groupes semi-simples déployés*, Annales Scientifiques de l'École Normale Supérieure (4) 2 (1969), 1–62 ([doi:10.24033/asens.1174](https://doi.org/10.24033/asens.1174)), Theorem 5.10 and Corollary 5.11, pp. 27–32.
- John Milnor, *Introduction to Algebraic $K$-Theory*, Annals of Mathematics Studies 72, Princeton University Press, 1971 ([doi:10.1515/9781400881796](https://doi.org/10.1515/9781400881796)), Chapter 11–12, Theorem 11.1 and Theorem 12.1, pp. 93–118.
