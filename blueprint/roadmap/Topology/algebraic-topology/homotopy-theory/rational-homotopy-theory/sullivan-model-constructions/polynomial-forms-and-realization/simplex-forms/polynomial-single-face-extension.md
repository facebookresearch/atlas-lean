# Extending a polynomial form from one face while keeping other faces zero

For n≥1, a polynomial form on a face Fi of Δ[n] that vanishes on its intersections with a chosen collection of other faces extends to a polynomial form on Δ[n] vanishing on those other faces.

## Proof sketch

Project from the opposite vertex onto Fi only on x=1−ti≠0. Choose N strictly larger than every denominator-clearing exponent, so all cleared coefficients retain a positive power of x and extend as polynomials vanishing at the opposite vertex. On Fi, x=1 and dx=0, so the restriction is the desired form. On any other face away from the opposite vertex, its restriction is pulled back from Fi∩Fj and is zero when prescribed. Polynomial continuity then proves zero on that whole face. For n=1 the other face is just the opposite vertex, where the chosen positive power proves zero directly; no undefined rational restriction at that vertex is evaluated.

## Depends on

- [Affine pullbacks of rational polynomial forms](rational-form-affine-pullback.md)

## Sources

- Stephen Halperin, Lectures on minimal models, Mémoires de la SMF (N.S.) 9–10 (1983), 1–261 — [source edition](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), Proof of Proposition13.8, pp173–174; Sullivan §7, polynomial example, p297.
