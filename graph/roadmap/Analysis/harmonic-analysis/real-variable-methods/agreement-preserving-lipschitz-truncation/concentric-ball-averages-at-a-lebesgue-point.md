# Concentric ball averages at a Lebesgue point

**Lemma (Kinnunen, §5.5, proof of Lemma 5.48, p. 149, at order one).** Let $f$ be real valued and locally Lebesgue integrable on $\mathbb R^n$. Write $B(z,s)$ for the open ball centered at $z$ of radius $s$, and write $f_B=|B|^{-1}\int_B f$ for its mean. Define

$$
f_1^\#(z)=\sup_{s>0}\frac{1}{s|B(z,s)|}\int_{B(z,s)}|f-f_{B(z,s)}|.
$$

If $z$ is a Lebesgue point, write $f^*(z)=\lim_{s\downarrow0} f_{B(z,s)}$. There is a constant $C(n)>0$ depending only on $n$ such that for every $r>0$,

$$
|f^*(z)-f_{B(z,r)}|\le C(n)r f_1^\#(z).
$$

Set $B_j=B(z,2^{-j}r)$ for $j=0,1,2,\ldots$. The difference of two successive means is the average of $f-f_{B_j}$ over $B_{j+1}$. Since $B_{j+1}\subset B_j$ and $|B_j|/|B_{j+1}|=2^n$, its absolute value is bounded by $2^n$ times the mean of $|f-f_{B_j}|$ on $B_j$, hence by $2^n 2^{-j}r f_1^\#(z)$. Telescope the successive differences, sum the geometric series, and use the Lebesgue-point limit of $f_{B_j}$.

## Depends on

- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Euclidean Volume](../../../../Geometry/convex-geometry/convex-bodies/symmetric-mahler-volume-bound/euclidean-volume.md)

## Sources

- Juha Kinnunen, *Sobolev Spaces* (Aalto University, 2026), [§5.5, Definition 5.47, p. 148](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=151) and [the concentric-ball argument in the proof of Lemma 5.48, p. 149](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=152); [application to the centered ball term in (5.63), p. 158](https://math.aalto.fi/~jkkinnun/files/sobolev_spaces.pdf#page=161).
