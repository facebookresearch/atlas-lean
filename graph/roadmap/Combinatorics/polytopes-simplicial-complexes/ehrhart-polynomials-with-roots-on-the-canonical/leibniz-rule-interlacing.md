# Fisk's Leibniz rule for interlacing

Let $f,f_1,g,g_1$ be real polynomials, each with
positive leading coefficient and only real roots. Suppose $f$ and $g$ have no common real root,
$f_1$ interlaces $f$, and $g_1$ interlaces $g$. Set $S=fg_1+f_1g$. Then $f_1g_1$ interlaces
$S$, $S$ interlaces $fg$, and $S$ has only real roots.

Here $p$ interlaces $q$ if both are nonzero and real-rooted, $\deg q=\deg p+1$, and their
roots in nondecreasing order, counted with multiplicity, satisfy $b_i\le a_i\le b_{i+1}$ for
$1\le i\le\deg p$, where $a_i$ belongs to $p$ and $b_i$ belongs to $q$.

## Remarks

The source's claims beyond the statement above. Kölbl, [Proposition 2, p. 6](https://math.colgate.edu/~integers/z68/z68.pdf#page=6),
says that the sum “in turn $\mathbb R$-interlaces $fg$, $fg_1$, and $f_1g$”. Fisk,
[Lemma 1.26, p. 16](https://arxiv.org/pdf/math/0612833v2#page=29), writes
“$f_1g,fg_1,fg\longleftarrow fg_1+f_1g\longleftarrow f_1g_1$”. The two comparisons with the
same-degree cross products do not hold in general, even if either order of alternation is allowed.

## Sources

- Max Kölbl, *Properties of Ehrhart Polynomials Whose Roots Lie on the Canonical Line*, INTEGERS 25 (2025), Article A68, [Definition 1 and Proposition 2, pp. 5–6](https://math.colgate.edu/~integers/z68/z68.pdf#page=5). Only the two degree-difference comparisons and the real-rootedness conclusion are asserted here.
- Steve Fisk, *Polynomials, roots, and interlacing*, [§1.1, (1.1.1), pp. 2–3](https://arxiv.org/pdf/math/0612833v2#page=15), [Lemma 1.26, pp. 16–17](https://arxiv.org/pdf/math/0612833v2#page=29) (forward direction), and [Lemma 1.31(1)–(2), pp. 18–19](https://arxiv.org/pdf/math/0612833v2#page=31) for positive sums with a common interlacer.
