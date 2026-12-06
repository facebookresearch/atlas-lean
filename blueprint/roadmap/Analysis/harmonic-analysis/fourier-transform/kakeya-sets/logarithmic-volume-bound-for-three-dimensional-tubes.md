# Logarithmic volume bound for dense tube directions in dimension three

The statement that there is a real $c>0$ such that for every natural $m$, real $0<\delta\le1$, and unit directions $v_i$ and unrestricted centers $x_i$ in $\mathbb R^3$, if $|v_i-v_j|\ge\delta$ for all $i\ne j$ and $m\delta^2\ge1$, then the finite union of $T_i=\bigcup_{-1/2\le t\le1/2}B(x_i+tv_i,\delta)$ has real Lebesgue volume at least

$$
\frac{c}{(1+\log(1/\delta))^{66}}.
$$

The balls are open, the directions are tested as unit vectors, and the separation scale is the actual radius.

## Remarks

The unrefereed OpenAI manuscript "Local smoothing for the Euclidean wave equation" (25 October 2026) states a logarithmic bound for tubes in another form, for the Kakeya maximal operator (Corollary 9.1), and claims the Kakeya maximal conjecture (Section 1.1); see [the page of that conjecture](kakeya-maximal-every-positive-loss.md).

## Depends on

Unit segments and their open tube neighborhoods as in the statement.

## Proof depends on

- [Arbitrary-dimensional logarithmic union estimate](logarithmic-volume-bound-for-separated-tubes.md).

## Proof outline

Specialize to $n=3$, evaluate $2n(2n+5)=66$, and discard the factor $m\delta^2$ using the stated lower bound. The arbitrary-dimensional statement remains a distinct, stronger one.

## Sources

- OpenAI, "Local smoothing for the Euclidean wave equation", manuscript dated 25 October 2026, Section 1.1 and Corollary 9.1, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Local-smoothing-for-the-Euclidean-wave-equation-October-25-2026/paper.pdf>. The source is an unrefereed preprint.
