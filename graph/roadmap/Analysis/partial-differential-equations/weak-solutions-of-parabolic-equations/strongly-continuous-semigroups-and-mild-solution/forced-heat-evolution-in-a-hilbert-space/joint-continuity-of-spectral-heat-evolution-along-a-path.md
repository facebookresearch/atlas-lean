# Joint continuity of spectral heat evolution along a continuous path

Let $A:D(A)\subset H\to H$ be self-adjoint on a complex Hilbert space, with $\langle Av,v\rangle\le0$ for $v\in D(A)$. For $s\ge0$ write $S(s)=e^{sA}$, defined by the spectral function $\lambda\mapsto e^{s\lambda}$ on the nonpositive spectrum of $A$. Let $h:[0,\infty)\to H$ be continuous. The map $(s,t)\mapsto S(s)h(t)$ is jointly continuous on $[0,\infty)\times[0,\infty)$. For each integer $k\ge1$ the map

$$
 (s,t)\longmapsto A^k S(s)h(t)
$$

is jointly continuous on $(0,\infty)\times[0,\infty)$, with values in $H$. Here $A^k$ is the $k$-fold operator composition on its natural domain.

## Depends on

- [Hilbert space](../../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md)
- [Densely defined Hilbert operators and their adjoints](../../../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../../../operator-theory/spectral-theory/unbounded-self-adjoint-and-trace-class-operators.md): the exponential is evaluated on the spectrum of $A$.
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Bounded linear operator between normed spaces, and its operator norm](../../../../operator-theory/bounded-operators/bounded-linear-operator.md): bound the difference of the two evolved vectors using the norm of the smoothed operator.

## Expansion

Attach strong continuity, contractivity, the semigroup law and the positive-time bound for $A^k e^{sA}$ from Driver’s Theorem 44.13, (44.9)–(44.10), pp. 938–939, used in Lemma 44.19.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=165), UC San Diego lecture notes, June 9, 2003, §44.1, Lemma 44.19 and its proof, printed p. 941; Theorem 44.13, pp. 938–939 (spectral heat evolution).
