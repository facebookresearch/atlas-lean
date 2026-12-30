# Complex solutions of sin z = β cos z for real β

Let $\beta\in\mathbb R$ and let $\theta=\arctan\beta\in(-\pi/2,\pi/2)$ be the real arctangent. For $z\in\mathbb C$,

$$
\sin z=\beta\cos z\quad\Longleftrightarrow\quad z\in\theta+\pi\mathbb Z .
$$

In particular every complex solution is real, and $\cos z\ne0$ at every solution.

## Depends on

- [Complex sine](complex-sine.md) and [complex cosine](complex-cosine.md)

## Proof depends on

- [Sine of a complex difference](identities-for-complex-sine-and-cosine/sine-of-a-complex-difference.md)
- [Zeros of the complex sine](zeros-of-the-complex-sine.md)
- [Complex sine on the real axis](identities-for-complex-sine-and-cosine/complex-sine-on-the-real-axis.md) and [complex cosine on the real axis](identities-for-complex-sine-and-cosine/complex-cosine-on-the-real-axis.md), for $\theta$
- The real arctangent satisfies $\tan\theta=\beta$ and $\cos\theta>0$ (`Real.tan_arctan` and `Real.cos_arctan_pos` in Mathlib)
- [Sum of squares of complex sine and cosine](identities-for-complex-sine-and-cosine/sum-of-squares-of-complex-sine-and-cosine.md), for the last remark

## Expansion

- Source check: compare with a textbook on complex analysis, with an exact place.

## Sources

- R. Gardner, *Complex Variables*, §3.34, "Trigonometric Functions", East Tennessee State University, revised 16 April 2024, <https://faculty.etsu.edu/gardnerr/5337/notes/Chapter3-34.pdf>, Lemma 3.34.B, p. 4, for the zeros of the complex sine, as background. The statement and its proof are derived here.
