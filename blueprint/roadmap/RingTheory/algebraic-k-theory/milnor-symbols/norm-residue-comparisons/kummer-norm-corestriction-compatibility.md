# Kummer classes commute with norm and corestriction

For a finite separable extension $E/F$ and a positive integer $m$ invertible in $F$,

$$
\kappa_m(N_{E/F}b)=\operatorname{cor}_{E/F}(\kappa_m(b))
\qquad (b\in E^\times),
$$

where the left and right classes lie in $H^1(F,\mu_m)$.

## Proof sketch

Embed $E$ in $F^{\mathrm{sep}}$ and use the Kummer exact sequence

$$
1\longrightarrow \mu_m(F^{\mathrm{sep}})\longrightarrow
(F^{\mathrm{sep}})^\times\xrightarrow{(-)^m}(F^{\mathrm{sep}})^\times
\longrightarrow 1.
$$

The finite coset transfer on a common homogeneous resolution commutes with
the connecting homomorphism on this sequence. In degree zero the coset
product on units is exactly $N_{E/F}$, the product over the $F$-embeddings of
$E$ into $F^{\mathrm{sep}}$. The connecting homomorphisms over $E$ and $F$ are
the Kummer maps, giving the displayed equality.

## Depends on

- [The Kummer homomorphism of a field](../symbols-and-relations/symbol-constructions-and-filtrations/kummer-homomorphism.md)
- [Corestriction for open subgroups](../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/corestriction.md)

## Proof depends on

- [The cochain formula for corestriction](../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/cochain-formula-for-corestriction.md)
- [Functoriality and the connecting homomorphisms](../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/change-of-group/functoriality-and-connecting-homomorphisms.md)
- [The long exact cohomology sequence](../../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/discrete-coefficients/long-exact-cohomology-sequence.md)

## Sources

- C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in Mathematics 145, AMS, 2013 — [source edition](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf), Chapter III, Exercise 6.10.1 and the proof of Proposition 6.10.3.
