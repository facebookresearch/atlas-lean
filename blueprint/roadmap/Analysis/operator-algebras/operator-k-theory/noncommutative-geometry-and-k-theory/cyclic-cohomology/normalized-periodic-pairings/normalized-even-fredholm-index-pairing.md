# The normalized even Fredholm pairing is the compression index

Let $(A,H,\Gamma,F,\pi)$ be a normalized even Fredholm module on a separable complex Hilbert space, with a unital grading-preserving representation of the unital complex algebra A. Assume $p\ge1$ and $[F,\pi(a)]\in S_p(H)$ for every a∈A. For even $n=2m\ge2$ with n>p and an idempotent $e\in M_r(A)$, the normalized periodic pairing with $\chi_n(F)$ equals

$$\operatorname{Index}\bigl(\pi_-(e)F_+\pi_+(e):\pi_+(e)H_+^r\to\pi_-(e)H_-^r\bigr).$$

The index convention is dimension of kernel minus dimension of cokernel.

## Proof sketch

The cyclic/periodic coefficient comparison and the existing normalization dictionary convert chi_n into the fixed even cyclic Fredholm character. The canonical even cyclic index theorem gives the displayed Fredholm compression index, including idempotents by its grading-preserving normalization argument. The unital representation makes the restricted cochain normalized for the chosen unit; a nonunital original representation is handled on its forced unitization instead.

## Depends on

- [The finite normalized even periodic pairing](normalized-even-periodic-pairing.md)
- [The normalized periodic Fredholm cocycle](../fredholm-characters-and-index-pairings/higson-normalized-fredholm-character.md)
- [Coefficient Hochschild cochains](../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)
- [The normalized periodic (b,B) cochain model](../fredholm-characters-and-index-pairings/normalized-periodic-cochain-model.md)
- [Normalized even and odd Fredholm modules](../../spectral-triples/summability-and-index-pairings/normalized-fredholm-module.md)
- [Schatten ideals and their norm conventions](../../../../../operator-theory/spectral-theory/schatten-operator-ideals.md)

## Proof depends on

- [The cyclic and finite periodic even pairing coefficients](normalized-even-pairing-cyclic-comparison.md)
- [The cyclic versus normalized-periodic index dictionary](../fredholm-characters-and-index-pairings/cyclic-fredholm-normalization-dictionary.md)
- [The even cyclic character computes the Fredholm index](../fredholm-characters-and-index-pairings/even-fredholm-cyclic-index-pairing.md)

## Expansion

- Construct and compare the normalized diagonal-coefficient Hochschild chains, scalar cochains and b,B maps in the actual held models.
- Compare matrix amplification, finite-cochain evaluation and the specific Chern-chain/transgression formulas; retain the generic HH hold and all genuine stable-idempotent inputs.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings6, AMS/CMI, 2006,71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Theorem2.27(b), Example2.28 and normalized Fredholm character, pp.80,82–83.
- Alain Connes, Noncommutative Geometry, Academic Press, 1994 — [source edition](https://alainconnes.org/wp-content/uploads/book94bigpdf.pdf), IV§1 Proposition4 and index proof, pp.303–304.
