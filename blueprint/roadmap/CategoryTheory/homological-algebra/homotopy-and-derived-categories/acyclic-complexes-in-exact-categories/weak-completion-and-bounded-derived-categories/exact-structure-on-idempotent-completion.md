# The exact structure on the idempotent completion

Let $\mathcal E$ be a small Quillen exact category and let
$\mathcal E^{\natural}$ be its additive idempotent completion. An object is a
pair $(A,e)$ with $e^2=e$; an arrow to $(B,f)$ is a map $u:A\to B$ satisfying
$u=fue$, and the identity of $(A,e)$ is $e$. The embedding $j$ sends $A$ to
$(A,1_A)$.

The pairs of composable arrows in $\mathcal E^{\natural}$ isomorphic to
summands of the images of conflations of $\mathcal E$ form an exact
structure. The fully faithful embedding $j$ preserves and reflects
conflations, and its essential image is closed under extensions.

## Proof sketch

The summand construction gives the exact structure of Bühler's Proposition
6.13. For extension closure, write a conflation with both endpoints in the
image as a summand of an original conflation. Pull the original row back
along the inclusion of the desired right endpoint and push it out along the
projection onto the desired left endpoint. Both changes are admissible in
$\mathcal E$ and are preserved by $j$: the biproduct presentation of each
of these bicartesian squares is a conflation. In the completion, the sum
presentation of the original row identifies the resulting conflation with
the given summand. Thus the given row comes from $\mathcal E$ up to
isomorphism. Reflection follows by the same identification and full
faithfulness.

## Depends on

- [Quillen exact categories](../../../../not-yet-classified/basic/exact-category.md)

## Sources

- T. Bühler, *Exact Categories*, Expositiones Mathematicae 28 (2010), 1–69 — [published article](https://doi.org/10.1016/j.exmath.2009.04.004); Remarks 6.3–6.4 and Proposition 6.13, with its proof reference to Thomason’s Appendix A.9.1.
