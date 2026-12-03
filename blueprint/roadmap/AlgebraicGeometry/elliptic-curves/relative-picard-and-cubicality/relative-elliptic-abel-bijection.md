# The degree-one construction represents the relative Picard functor

For C/S elliptic, x↦P_x gives a natural bijection between C(T) and rigidified
degree-zero line classes on C_T for every T→S. Thus Pic^0_(C/S) is represented by a
smooth proper connected group scheme, with its group law induced by tensor product.

## Proof sketch

Twist a degree-zero line by the zero divisor. Relative degree-one cohomology gives its
evaluation line and a unique effective degree-one divisor, hence a unique section x.
Normalizing along zero removes the pullback line from T and recovers P_x. Uniqueness
makes the construction natural under arbitrary base change. The tensor functor
transports its group structure to the represented curve.

## Depends on

- [Rigidified relative Picard functor of an elliptic curve](relative-elliptic-picard-functor.md)

## Proof depends on

- [A relative degree-one line determines one section](elliptic-degree-one-effective-divisor.md)
- [Global functions of a relative elliptic curve](elliptic-global-functions.md)

## Sources

- B. Conrad, Arithmetic moduli of generalized elliptic curves, Journal of the Institute of Mathematics of Jussieu 6 (2007), 209–278 — [checked edition](https://math.stanford.edu/~conrad/papers/kmpaper.pdf), §2.2, rigidified Picard interpretation.
- The Stacks Project Authors, commit a 04446e57ec1fbc252a871afcec7752fb2807b14 — [checked edition](https://stacks.math.columbia.edu/tag/0B9S), Lemma 36.32.3 degree-one cohomology criterion; compared with the pinned TeX at a 04446e57ec1fbc252a871afcec7752fb2807b14.
- M. Ando, M. J. Hopkins and N. P. Strickland, Elliptic spectra, the Witten genus and the theorem of the cube, Inventiones Mathematicae 146 (2001), 595–687 — [checked edition](https://doi.org/10.1007/s002220100175), Theorem 2.55, relative Abel theorem used in its proof.
