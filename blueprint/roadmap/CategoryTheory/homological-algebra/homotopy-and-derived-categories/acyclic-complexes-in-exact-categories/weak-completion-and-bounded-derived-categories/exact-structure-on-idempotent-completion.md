# The exact structure on the idempotent completion

Let $\mathcal E$ be a small Quillen exact category and let
$\mathcal E^{\natural}$ be its additive idempotent completion. An object is a
pair $(A,e)$ with $e^2=e$; an arrow to $(B,f)$ is a map $u:A\to B$ satisfying
$u=fue$, and the identity of $(A,e)$ is $e$. The embedding $j$ sends $A$ to
$(A,1_A)$.

The pairs of composable arrows in $\mathcal E^{\natural}$ isomorphic to
summands of the images of conflations of $\mathcal E$ form an exact
structure. The fully faithful embedding $j$ preserves and reflects
conflations.

## Proof sketch

The formula for morphisms between $(A,1_A)$ and $(B,1_B)$ identifies
that hom-set with $\operatorname{Hom}_{\mathcal E}(A,B)$. Proposition 6.13 gives the
exact structure consisting of direct summands of original conflations,
as well as preservation and reflection of conflations by $j$.

## Depends on

- [Quillen exact categories](../../../../not-yet-classified/basic/exact-category.md)

## Sources

- T. Bühler, *Exact Categories*, Expositiones Mathematicae 28 (2010), 1–69 — [published article](https://doi.org/10.1016/j.exmath.2009.04.004); §6.3–6.4 and Proposition 6.13 ([checked author version](https://arxiv.org/pdf/0811.1480v2), pp. 20–22).
