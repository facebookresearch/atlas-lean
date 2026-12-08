# Robust implementation equals ex post implementation in separable environments

In a [separable environment](separable-environments.md), the following are equivalent: $F$ is interim implementable on all [type spaces](type-spaces-with-known-payoff-types.md); on all common prior type spaces; on all finite common prior type spaces; on all payoff type spaces; and $F$ is [ex post implementable](interim-and-ex-post-implementability.md).

## Proof sketch

Implementability on all type spaces implies it on each smaller class; implementability on all finite common prior type spaces, or on all payoff type spaces, implies ex post implementability by the [degenerate type space result](interim-implementability-on-degenerate-type-spaces-implies-ex-post-implementability-in-separable-environments.md); and ex post implementability implies implementability on every type space by [the first comparison](ex-post-implementability-implies-interim-implementability-on-every-type-space.md).

## Depends on

- [Separable environments](separable-environments.md)
- [Type spaces with known payoff types](type-spaces-with-known-payoff-types.md)
- [Interim and ex post implementability](interim-and-ex-post-implementability.md)

## Proof depends on

- [Ex post implementability implies interim implementability on every type space](ex-post-implementability-implies-interim-implementability-on-every-type-space.md)
- [Interim implementability on degenerate type spaces implies ex post implementability in separable environments](interim-implementability-on-degenerate-type-spaces-implies-ex-post-implementability-in-separable-environments.md)

## Remarks

The source's claims beyond the statement above. Corollary 1 (p. 1795) is printed as: "In separable environments, the following statements are equivalent: 1. $F$ is interim implementable on all type spaces. 2. $F$ is interim implementable on all common prior type spaces. 3. $F$ is interim implementable on all payoff type spaces. 4. $F$ is interim implementable on all common prior payoff type spaces. 5. $F$ is ex post implementable." The statement on this page replaces item 4 by all finite common prior type spaces, which the proof of Proposition 2 likewise settles.

## Sources

- Dirk Bergemann and Stephen Morris, "Robust Mechanism Design", Econometrica 73(6) (2005), 1771–1813, doi:10.1111/j.1468-0262.2005.00638.x, Section 4.1, Corollary 1 and its proof (p. 1795).
