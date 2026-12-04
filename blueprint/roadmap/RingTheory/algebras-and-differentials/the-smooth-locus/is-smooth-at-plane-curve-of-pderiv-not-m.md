# A plane curve is smooth where a partial derivative is a unit

Let `A` be a commutative ring,
`f ∈ A[x, y]` and `B = A[x, y] / (f)`, with `x = X 0` and `y = X 1`. If `q` is a prime of `B` that
does not contain the image of the partial derivative `∂f/∂x_i` (`MvPolynomial.pderiv i f`) for
some `i`, then `B` is smooth over `A` at `q`. With `i = 1` this is: `A → B` is smooth at `q` if
`f_y ∉ q`; with `i = 0`, if `f_x ∉ q`.

This is the "if" direction of the Jacobian criterion, The Stacks Project, Lemma 10.137.15
(Tag 00TE), for one equation in two variables, but without that lemma's hypothesis that `B` is a
relative global complete intersection. With `g` the image of `∂f/∂x_i`,
`B[1/g] = A[x, y, t]/(f, t g - 1)` is standard smooth (Definition 10.137.5, Tag 00T6): the
determinant of the partial derivatives of `f` and `t g - 1` with respect to `x_i` and `t` is `g²`,
a unit. So `B[1/g]` is smooth over `A` (Lemma 10.137.6 (1), Tag 00T7), and as `g ∉ q`, `A → B` is
smooth at `q` in the sense of Definition 10.137.10 (Tag 00TB). The differentials of `B` are
described by `MvPolynomial.kaehlerDifferential_planeCurve`.

## Sources

- The Stacks Project, read on its website on 30 November 2026, whose source repository <https://github.com/stacks/stacks-project> was then at commit `a04446e57ec1fbc252a871afcec7752fb2807b14` (28 July 2026): Lemma 10.137.15 (Tag 00TE), Definition 10.137.5 (Tag 00T6), Lemma 10.137.6 (Tag 00T7) and Definition 10.137.10 (Tag 00TB).
