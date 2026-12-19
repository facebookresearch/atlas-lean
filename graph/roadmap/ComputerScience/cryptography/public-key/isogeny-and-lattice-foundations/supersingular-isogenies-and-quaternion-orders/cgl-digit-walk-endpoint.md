# Endpoint of a digit-labelled supersingular isogeny walk

Fix distinct primes $p,\ell$ with $p\equiv1\pmod{12}$ and a length $n\ge1$. Each vertex $v$ of the supersingular $\ell$-isogeny graph is a $j$-invariant in $\mathbb F_{p^2}$. Choose a representative curve $E_v/\mathbb F_{p^2}$ at each vertex. Take subgroups, quotients and isomorphisms over $k=\overline{\mathbb F}_p$.

Write $D=\{0,\ldots,\ell-1\}$ and let $S_v$ be the set of order-$\ell$ subgroups of $E_v(k)$, one for each of the $\ell+1$ outgoing edges. Fix a start vertex $v_0$ and the following labelling data:

- an injection $\lambda_{\rm start}:D\to S_{v_0}$ for the first step;
- for each vertex $v$ and excluded subgroup $B\in S_v$, a bijection $\lambda_{v,B}:D\to S_v\setminus\{B\}$ for the next step.

For a word $(d_1,\ldots,d_n)\in D^n$, put $H_1=\lambda_{\rm start}(d_1)$. At step $i$ put $v_i=j(E_{v_{i-1}}/H_i)$. Write $\varphi'_i:E_{v_{i-1}}\to E_{v_i}$ for the quotient by $H_i$ followed by any isomorphism onto the fixed representative. If $i<n$, take the [reverse edge kernel](cgl-reverse-edge-kernel.md) $B_i=\ker(\widehat{\varphi'_i})$ and set $H_{i+1}=\lambda_{v_i,B_i}(d_{i+1})$. This excludes the reverse edge, not every edge leading to the previous vertex.

The endpoint function is

$$
h:D^n\longrightarrow\mathbb F_{p^2},\qquad h(d_1,\ldots,d_n)=v_n.
$$

For $n=1$ only the start labelling is used. Two conventions of this endpoint function are explicit: the input is a word of exactly $n$ base-$\ell$ digits, with leading zeros retained, and $\lambda_{\rm start}$ labels $\ell$ of the $\ell+1$ outgoing edges. Charles, Goren and Lauter describe base conversion in §3 and fix the input bit length in §5.1; they do not prescribe a fixed-width conversion for $\ell\ne2$ or specify which first edge to omit. Varying the start vertex, with its start labelling, gives a family of functions.

The output of $h$ is the endpoint $j$-invariant itself. Charles, Goren and Lauter propose a separate linear congruential map from $\mathbb F_{p^2}$ to $\mathbb F_p$ in §4. Equality of the compressed values alone does not establish equality of the endpoint $j$-invariants.

## Depends on

- [Supersingular isogeny graphs](supersingular-isogeny-graph.md)
- [The number of cyclic subgroups, in particular those of prime order](../../../../../AlgebraicGeometry/elliptic-curves/isogeny-chains-and-supersingular-graphs/number-of-cyclic-subgroups-of-prime-power-torsion.md)
- [The reverse edge of a supersingular isogeny](cgl-reverse-edge-kernel.md)
- [Chains of isogenies without backtracking](../../../../../AlgebraicGeometry/elliptic-curves/isogeny-chains-and-supersingular-graphs/isogeny-chain-without-backtracking.md)

## Proof depends on

None.

## Sources

- Denis X. Charles, Eyal Z. Goren and Kristin E. Lauter, [“Cryptographic Hash Functions from Expander Graphs”](https://doi.org/10.1007/s00145-007-9002-x), *Journal of Cryptology* 22 (2009), 93–113, §§2.2–4 (digits as directions, consistent edge ordering, endpoint and subsequent compression) and the Notation paragraph in §5.1 (the start-indexed family).
- Anamaria Costache, Brooke Feigon, Kristin Lauter, Maike Massierer and Anna Puskás, [“Ramanujan graphs in cryptography”](https://doi.org/10.1007/978-3-030-19478-9_1), in *Research Directions in Number Theory* (2019), 1–40; [arXiv:1806.05709v2](https://arxiv.org/abs/1806.05709v2), §3, description of the hash with $j$-invariant output.
- Luca De Feo, [“Mathematics of Isogeny Based Cryptography”](https://arxiv.org/abs/1711.04062v1) (2017), §13 and Fig. 10, for deterministic edge labels and the illustrated walk on input `010101` in a 3-regular graph.
