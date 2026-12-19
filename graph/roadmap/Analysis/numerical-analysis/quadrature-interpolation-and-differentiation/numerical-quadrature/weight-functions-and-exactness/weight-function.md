# Weight function

Let $a < b$ be real numbers. A *weight function* on $[a, b]$ is a function $w : (a, b) \to \mathbb{R}$ on the open interval that is continuous, satisfies $w(x) \ge 0$ for every $x \in (a, b)$, and has positive integral

$$\int_{(a, b)} w(x)\, dx > 0,$$

where the integral is the Lebesgue integral over the open interval, taken to be $0$ when $w$ is not integrable. Such a $w$ is therefore [integrable](../integrable-weight.md) on $(a, b)$, with a finite positive integral. No values at the endpoints and no extension to $[a, b]$ are required, so $w$ may be unbounded near $a$ or near $b$.

## Sources

- D. Levy, *Introduction to Numerical Analysis*, lecture notes, Department of Mathematics, University of Maryland, version of 4 January 2021, Section 6.6, its opening sentence and (6.27). <https://www.math.umd.edu/~dlevy/resources/notes.pdf>
