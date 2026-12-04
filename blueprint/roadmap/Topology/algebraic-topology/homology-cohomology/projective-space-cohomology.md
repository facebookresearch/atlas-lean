# The integral cohomology ring of finite complex projective space

For each $n\geq 0$, the graded integral cohomology ring of $\mathbb{CP}^n$
is

$$
H^*(\mathbb{CP}^n;\mathbb Z)\cong\mathbb Z[x]/(x^{n+1}),\qquad |x|=2.
$$

For $n\geq 1$, normalize $x$ so that it evaluates to $1$ on the
complex-oriented projective line $\mathbb{CP}^1\subset\mathbb{CP}^n$.
For $n=0$ the quotient sets $x=0$. The usual linear inclusion of
projective spaces pulls back the normalized generator to the normalized
generator (or to zero when the smaller space is a point).

## Depends on

- [The cup product](cup-product.md)

## Proof depends on

- [Cellular homology](cellular-homology.md)
- [The cohomology long exact sequence of a pair](singular-cohomology/relative-cochain-sequence/full-native-cohomology-sequence-comparison.md), to pass between classes with support and absolute classes.
- [Small singular chains for a cover](singular-cohomology/subdivision-and-small-cochains/support-preserving-small-chain-retraction.md), for excision on relative cochains in a coordinate chart.
- [Local cross products of integral cohomology generators](local-cohomology-product-of-generators.md), for the product in the coordinate chart.

## Expansion

Use the CW structure with one cell in each even degree to compute the
groups and restriction maps. For the product in degree $2n$, let
$i+j=n$ with $i,j>0$ and choose coordinate subspaces $\mathbb{CP}^i$
and $\mathbb{CP}^j$ meeting at one point $p$. The complement of
$\mathbb{CP}^j$ retracts onto $\mathbb{CP}^{i-1}$ by scaling its
complementary coordinates, and likewise with $i$ and $j$ interchanged.
The pair sequences therefore identify the degree $2i$ and $2j$ classes
with classes supported on $\mathbb{CP}^j$ and $\mathbb{CP}^i$, respectively.

Restrict to the affine chart at $p$, where the two subspaces are the
coordinate factors of $\mathbb C^i\times\mathbb C^j$. Compare the
relative classes with the local generators by restriction to the
transverse projective subspaces and excision. The local cross product
is a generator, so its image in ordinary top-degree cohomology is a
generator too. Apply this with $i=1$ to show inductively that the
powers of the normalized degree-two class generate.

## Sources

- [Allen Hatcher, *Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, 2015 reprinting, §3.2, “Spaces with Polynomial Cohomology,” Theorem 3.19 (originally numbered Theorem 3.12).
