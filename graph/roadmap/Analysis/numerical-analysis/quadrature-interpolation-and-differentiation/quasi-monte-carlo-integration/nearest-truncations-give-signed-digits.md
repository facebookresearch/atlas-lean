# Nearest truncations in base b have digits of size at most b/2

Let $b\ge2$ be an integer and let $z\in[0,1]$. Put $z_0=0$, and for $k\ge1$ let $z_k$ be the integer multiple of $b^{-(k-1)}$ that is nearest to $z$, the larger one in case of a tie. Then for every $k\ge1$

$$
0\le z_k\le1\qquad\text{and}\qquad|z-z_k|\le\tfrac12\,b^{-(k-1)},
$$

and for every $k\ge0$ there is an integer $a_k$ with

$$
z_{k+1}-z_k=a_kb^{-k},\qquad a_0\in\{0,1\},\qquad|a_k|\le\lfloor b/2\rfloor\quad(k\ge1).
$$

So $z=\sum_{k\ge0}a_kb^{-k}$ is an expansion of $z$ in base $b$ with signed digits.

## Depends on

None.

## Proof depends on

- [Rounding with ties towards the ceiling](../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/rounding-with-ties-towards-the-ceiling/statement.md): the rounding function and its upward tie rule.
- [The interval test for the integer floor](../../../../Algebra/ordered-algebraic-structures/archimedean-and-floor/the-interval-test-for-the-integer-floor/statement.md): $\lfloor x\rfloor=z$ exactly when $z\le x<z+1$.
- Properties of rounding: $\operatorname{round}x=\lfloor x+1/2\rfloor$, $|x-\operatorname{round}x|\le1/2$, $|x-\operatorname{round}x|\le|x-n|$ for every integer $n$, and $\operatorname{round}n=n$ for integers $n$ (Mathlib, `round_eq`, `abs_sub_round`, `round_le`, `round_intCast`).
- The floor function is monotone, satisfies $\lfloor a\rfloor\le a<\lfloor a\rfloor+1$, and commutes with adding an integer (Mathlib, `Int.floor_mono`, `Int.floor_le`, `Int.lt_floor_add_one`, `Int.le_floor`, `Int.floor_add_intCast`).
- A telescoping sum equals the difference of its end terms (Mathlib, `Finset.sum_range_sub`).
- [When powers in an ordered field tend to zero](../../../sequences-and-series/convergence/limits-of-specific-sequences-and-partial-sums/tendsto-pow-at-top-nhds-zero-iff.md): $(1/b)^n\to0$.
- [Squeeze theorem for limits in an order topology](../../../sequences-and-series/limits-of-real-sequences/squeeze.md): from the error bound to convergence of the partial sums.

## Expansion

- Formalize the signed-digit expansion given by nearest truncations in base $b$.

## Sources

- H. Faure and C. Lemieux, Low-discrepancy sequences: Atanassov's methods revisited, *Mathematics and Computers in Simulation* 132 (2017), 236–256, [publisher's in-press version on the author's page](https://www.math.uwaterloo.ca/~clemieux/papers/onlineVersionOct5.pdf): §2, proof of Theorem 1, p. 4, for the use of signed digits in base $b$ and of the partial sums of such an expansion. The construction by nearest multiples and the statement above are derived here.
