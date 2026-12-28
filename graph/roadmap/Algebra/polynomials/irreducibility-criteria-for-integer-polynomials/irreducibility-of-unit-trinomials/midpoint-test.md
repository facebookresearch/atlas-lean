# Detecting three signed terms in a mirror product

Let $f\in\mathbb Z[X]$ and form $H=f f^\star$, using the mirror that reverses the coefficient block between the first and last nonzero terms. Put $a=\operatorname{natTrailingDegree}(H)$ and $b=\operatorname{natDegree}(H)$, the least and greatest supported exponents, both taken as zero for $H=0$. Then

$$f\text{ is a unit trinomial}\quad\Longleftrightarrow\quad [X^{\lfloor(a+b)/2\rfloor}]H=3.$$

The index in this formula refers to the product $H$, not the middle of the three exponents in $f$.

## Related results

- [Integer trinomials with unit coefficients](unit-coefficients.md)
- [The mirror of a trinomial keeps its outer exponents](reflected-exponents.md)

## Sources

- Keith Conrad, [*Irreducibility of $x^n-x-1$*](https://kconrad.math.uconn.edu/blurbs/ringtheory/irredselmerpoly.pdf), PDF dated 10 August 2026, §2, pp. 1–2, states the square-sum coefficient identity for an ordinary reciprocal product and uses the integer value three in Step 3. The criterion formulated with both endpoint exponents of the mirror product is the pinned theorem.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.isUnitTrinomial_iff'](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Polynomial/UnitTrinomial.lean#L178 "Polynomial.isUnitTrinomial_iff'").
