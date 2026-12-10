# Random prime generation with Miller–Rabin

On unary input `1ⁿ`, draw at most `3n²`
independent uniform odd `n`-bit candidates, test each with `n` independent uniform bases in
`1, …, p - 1`, and return the first passing candidate. Composite output has probability at
most `3n² 4⁻ⁿ ≤ 3n² 2⁻ⁿ`. Assuming the stated prime-density bound among all `n`-bit integers
above a threshold `n₀ ≥ 3`, failure has probability at most `exp (-n)`. Every prime in these
intervals is odd, so restricting to odd candidates preserves the density lower bound.

The operation charge is polynomial in the unary input length. The quadratic schoolbook
price and quartic per-trial overhead allowance give a polynomial bit-work charge;
uniform sampling is a primitive in the operation model and has expected polynomial bit cost
when implemented by rejection. These are explicit cost models, not verified physical timings.

Two independent runs give raw RSA factors with composite-factor probability at most
`6n² 4⁻ⁿ` and missing-output probability at most `2 exp (-n)`. Equal factors are not resampled:
a union bound over the two candidate lists bounds collision probability by
`9n⁴ / 2^(n-2)`. Thus failure to obtain factors of a certified `RSA.Key` additionally includes
this collision term, separately from missing output. Distinct prime outputs support
`RSA.Key.ofTotient` for any exponents
satisfying its totient condition; the modulus is their product. The two-run charge remains
polynomial. No probabilistic witness-count estimate is assumed as a hypothesis.

## Sources

- J. Katz and Y. Lindell, *Introduction to Modern Cryptography*, 3rd ed., CRC Press, 2020; D. E. Knuth, *The Art of Computer Programming*, vol. 2, *Seminumerical Algorithms*, 3rd ed., Addison-Wesley, 1997.
