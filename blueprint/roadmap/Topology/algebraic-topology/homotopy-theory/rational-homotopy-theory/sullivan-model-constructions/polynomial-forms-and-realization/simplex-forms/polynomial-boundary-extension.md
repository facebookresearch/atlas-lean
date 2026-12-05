# Extending polynomial forms from the entire boundary

For every n and every cochain degree, Ωn→A_PL(∂Δ[n]) is surjective. Consequently the polynomial-form system on every simplicial set is extendable.

## Proof sketch

Treat the boundary faces successively. Subtract the already constructed extension; the residual on the next face vanishes on the intersections with the earlier faces. Extend it by the single-face lemma while keeping those earlier faces zero. At n=0 the target is the zero algebra of the empty boundary. Pullback gives the assertion for every simplex of every K.

## Depends on

- [The polynomial-form system on a simplicial set](polynomial-simplex-coefficient-system.md)
- [Sullivan’s polynomial differential forms](../../../sullivan-polynomial-forms.md)

## Proof depends on

- [Extending a polynomial form from one face while keeping other faces zero](polynomial-single-face-extension.md)

## Sources

- Stephen Halperin, Lectures on minimal models, Mémoires de la SMF (N.S.) 9–10 (1983), 1–261 — [source edition](https://smf.emath.fr/system/files/filepdf/MSMF_1983_2_9-10__1_0_0.pdf), Proposition13.8, pp173–174.
