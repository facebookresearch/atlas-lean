# The prime-invertible motivic Steenrod algebra

Let ell be a prime. Let $S$ be noetherian of finite Krull dimension and essentially
smooth over a field, and let $\ell$ be invertible on $S$. The algebra of bistable
mod-$\ell$ motivic cohomology operations is the algebra generated over
$H^{*,*}_{\mathrm{mot}}(S;\mathbb Z/\ell)$ by the Bockstein and reduced powers. Its
coefficient basis consists of admissible monomials
$\beta^{\epsilon_r}P^{i_r}\cdots\beta^{\epsilon_1}P^{i_1}\beta^{\epsilon_0}$, with
$i_j>0$, $\epsilon_j\in\{0,1\}$ and $i_{j+1}\ge\ell i_j+\epsilon_j$.

## Proof sketch

Reduce to a perfect base field using essentially smooth base change. Compare motives of
motivic Eilenberg–MacLane spaces with split Tate objects. In positive characteristic use
étale realization for the coefficient comparison and Gabber alterations/ell-dh descent
for the fundamental square; this replaces the characteristic-zero resolution argument.

## Depends on

- [Canonical Power Operations](../../../not-yet-classified/motivic-reduced-power/canonical-power-operations.md)
- [Bockstein](../../../not-yet-classified/motivic-bockstein-models/bockstein.md)
- [Motivic Eilenberg–MacLane spectra](../../motives-and-cohomology/motivic-cohomology-and-comparisons/cohomology-operations-and-eilenberg-maclane-spectra/motivic-eilenberg-maclane-spectrum.md)

## Proof depends on

- [Canonical Power Operations](../../../not-yet-classified/motivic-reduced-power/canonical-power-operations.md)

## Sources

- Hoyois–Kelly–Østvær, “The motivic Steenrod algebra in positive characteristic, ” JEMS 19 (2017), 3813–3849 — [checked edition](https://doi.org/10.4171/jems/754), Theorem 1.1(1)–(2); §§3–4 proof outline.
- Voevodsky, “Motivic Eilenberg–MacLane spaces, ” Publications Mathématiques de l’IHÉS 112 (2010), 1–99 — [checked edition](https://www.numdam.org/item/PMIHES_2010__112__1_0.pdf), Theorem 3.49, characteristic-zero comparison only.

## Expansion

Construct the generated motivic operation algebra, its admissible basis, and its
dual presentation using the geometric reduced powers. This requires the classical
admissible spanning theorem, the lens-space power action, the Milnor triangular
pairing, and the generated classical dual presentation, together with their ordinary
cohomology and Eilenberg–MacLane-spectrum prerequisites.

The subsequent classification of all bistable operations also needs the
finite-coefficient motivic-to-étale comparison, split-Tate Eilenberg–MacLane motives,
and the positive-characteristic fundamental-square and ell-dh-descent arguments.
Hoyois–Kelly–Østvær §3.3, Lemma 3.5 explicitly uses Voevodsky's 2011 Theorem 6.17.
Place this full classification after that comparison and the norm-residue induction;
the induction uses the independently generated operations.
