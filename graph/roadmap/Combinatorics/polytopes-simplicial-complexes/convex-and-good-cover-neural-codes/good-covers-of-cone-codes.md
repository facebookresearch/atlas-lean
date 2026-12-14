# Good covers of cone codes detect contractibility

Let $\Delta$ be a finite simplicial complex with at least one vertex. Form $\mathcal C_v(\Delta)$ by taking all faces of the cone over $\Delta$ on a new vertex $v$ except the singleton $\{v\}$. Then

$$
\mathcal C_v(\Delta)\text{ is a good-cover code}\quad\Longleftrightarrow\quad |\Delta|\text{ is contractible}.
$$

## Proof sketch

The code generates the whole cone. Its only missing face is $\{v\}$, so the mandatory-codeword criterion reduces local goodness to a single test: is the link of $\{v\}$ contractible? This link is precisely $\Delta$. Local goodness in turn is equivalent to realizability by a good cover.

## Depends on

- [The cone code with its apex word omitted](cone-code.md)
- [Convex and good-cover neural codes](convex-and-good-cover-codes.md)
- [Contractible space](../../../Topology/algebraic-topology/homotopy-theory/contractibility-and-local-contractibility/contractible-space.md)

## Proof depends on

- [Local goodness from missing intersections of maximal codewords](mandatory-codeword-test.md)
- [Local goodness is equivalent to having a good cover](local-goodness-iff-good-cover.md)

## Sources

- Aaron Chen, Florian Frick and Anne Shiu, [*Neural codes, decidability, and a new local obstruction to convexity*](https://doi.org/10.1137/18M1186563), SIAM Journal on Applied Algebra and Geometry 3 (2019), 44–66. In [arXiv:1803.11516v2](https://arxiv.org/abs/1803.11516v2), see the proof of Theorem 4.3 and its construction revisited in §4.2; Definition 2.8 identifies the apex link, Proposition 2.18 gives the mandatory-codeword criterion, and Theorem 3.13 identifies locally good and good-cover codes.
