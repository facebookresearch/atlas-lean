# Motivic smooth purity

For a smooth separated finite-type morphism $f:T\to S$ of quasi-compact quasi-separated
schemes, there is a canonical equivalence of functors $\operatorname{Th}(T_f)\otimes
f^*(-)\simeq f^!(-)$, where $T_f$ is the relative tangent vector bundle. The left
adjoint of $f^*$ is therefore $f_\sharp=f_!(\operatorname{Th}(T_f)\otimes-)$, with the
corresponding smooth base-change and projection formulas.

## Proof sketch

Apply Ayoub’s smooth-purity equivalence in the six-operation formalism. Translate the
source cotangent-sheaf twist into the geometric tangent-bundle convention fixed above.

## Depends on

- [Motivic Thom twists](motivic-thom-twist.md)
- [Motivic exceptional operations](motivic-exceptional-operations.md)
- [Smooth motivic pushforward](motivic-smooth-pushforward.md)

## Sources

- Déglise–Jin–Khan, “Fundamental classes in motivic homotopy theory, ” JEMS 23 (2021), 3935–3993 — [checked edition](https://doi.org/10.4171/jems/1094), §2.1.7; §2.1.4 sheaf convention.

## Expansion

Construct the purity transformation for a smooth separated finite-type morphism
using the smooth diagonal and its normal bundle, and prove that it is invertible.
Identify that normal bundle with the relative tangent bundle and compare the resulting
Thom twist with the exceptional inverse image. The construction must include the
adjunction, base-change, and projection-formula compatibilities in the stated general
base setting. The cited §2.1.7 recalls Ayoub's purity theorem; these construction and
proof packages are needed before it can establish the equivalence above.
