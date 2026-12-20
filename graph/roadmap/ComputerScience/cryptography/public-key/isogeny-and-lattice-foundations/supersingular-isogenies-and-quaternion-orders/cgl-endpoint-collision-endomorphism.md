# A CGL endpoint collision gives a non-scalar endomorphism of the start curve

Let $p$ and $\ell$ be distinct primes with $p\equiv 1\pmod{12}$, and let $n\ge 1$ be an integer. Fix the Charles–Goren–Lauter endpoint walk $h$ on the supersingular $\ell$-isogeny graph. Use the same representative curves $E_j$, start vertex $j_0$ and injective edge labellings for both inputs. Work over $k=\overline{\mathbb F}_p$.

Suppose distinct strings $d,d'\in\{0,\ldots,\ell-1\}^n$ have the same endpoint $h(d)=h(d')=v$ in $\mathbb F_{p^2}$. Let $f_d,f_{d'}\colon E_{j_0}\to E_v$ be the composites of their respective chains of $\ell$-isogenies without backtracking, using the chosen representatives at each step.

Then $f_d$ and $f_{d'}$ are cyclic isogenies of degree $\ell^n$ with **different kernels** in $E_{j_0}(k)$. Following the first map by the dual of the second gives an endomorphism of the start curve:

$$
\alpha=\widehat{f_{d'}}\circ f_d\colon E_{j_0}\longrightarrow E_{j_0},
\qquad \deg\alpha=\ell^{2n}.
$$

It is non-scalar: $\alpha\ne[m]$ for every integer $m$, where $[m]$ denotes multiplication by $m$. In particular, $\alpha$ is neither $[\ell^n]$ nor $-[\ell^n]$, and is not $[\ell^n]$ followed by an automorphism of $E_{j_0}$.

The collision must be on the full endpoint $j$-invariant, not merely on a compressed value. No hardness assertion is part of the implication.

## Depends on

- [The Charles–Goren–Lauter walk with endpoint output](cgl-endpoint-walk-hash.md)
- [Supersingular l-isogeny graphs](supersingular-isogeny-graph.md)
- [Supersingular elliptic curves and isogenies](supersingular-curves.md)
- [Isogeny of elliptic curves](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/isogeny-of-elliptic-curves.md)
- [Composition of isogenies](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/comp.md)
- [Chain of isogenies without backtracking](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogeny-chains-and-supersingular-graphs/isogeny-chain-without-backtracking.md)
- [Cyclic isogeny](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogeny-chains-and-supersingular-graphs/cyclic-isogeny.md)
- [Existence and uniqueness of the dual isogeny](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/dual-isogeny.md)
- [Automorphism groups of elliptic curves](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/endomorphism-rings-and-complex-multiplication/automorphism-group-of-an-elliptic-curve.md)

## Proof depends on

- [A CGL endpoint preimage gives an isogeny chain of the prescribed length](cgl-endpoint-preimage-isogeny.md)
- [Supersingular curves have only the automorphisms plus or minus one when p is 1 mod 12](../../../../../AlgebraicGeometry/elliptic-curves/elliptic-curves-over-finite-fields/supersingular-elliptic-curves/supersingular-automorphisms-when-p-is-one-mod-twelve.md)
- [Cyclic prime-power isogenies correspond to chains without backtracking](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogeny-chains-and-supersingular-graphs/cyclic-isogenies-correspond-to-non-backtracking-chains.md)
- [Two different equal-length paths without backtracking between supersingular curves give a non-scalar endomorphism](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogeny-chains-and-supersingular-graphs/distinct-equal-length-paths-give-a-non-scalar-endomorphism.md)
- [Degrees of isogenies multiply under composition](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/degree-is-multiplicative.md)
- [Multiplication by m has degree m squared](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/degree-of-multiplication-by-m.md)

## Sources

- Aurel Page and Benjamin Wesolowski, *The supersingular Endomorphism Ring and One Endomorphism problems are equivalent*, [arXiv:2309.10432v2](https://arxiv.org/pdf/2309.10432v2), §2.3 (degrees and duals), §8.1, pp. 37–38 (digit labelling and the first paragraph of the proof of Theorem 8.1, here for two strings of length $n$). Published in [EUROCRYPT 2024](https://doi.org/10.1007/978-3-031-58751-1_14), pp. 388–417 (not read; unverified).
- Anamaria Costache, Brooke Feigon, Kristin Lauter, Maike Massierer and Anna Puskás, *Ramanujan graphs in cryptography*, [arXiv:1806.05709v2](https://arxiv.org/pdf/1806.05709v2), §2, pp. 4–5 (degrees, kernels and edges up to target automorphisms), Lemmas 4.2 and 4.4 and Corollary 4.5 (correspondence between paths and cyclic isogenies). Published in [Research Directions in Number Theory](https://doi.org/10.1007/978-3-030-19478-9_1), 2019, pp. 1–40 (not read; unverified).
- Taha Hedayat, Sarah Arpin and Renate Scheidler, [The spine of a supersingular $\ell$-isogeny graph](https://cspages.ucalgary.ca/~rscheidl/Papers/conm16808.pdf), *Contemporary Mathematics* 840 (2026), §2, p. 77 (supersingularity criteria for $j=0,1728$), and Steven D. Galbraith, *Mathematics of Public Key Cryptography*, [extended and corrected version 2.0, Chapter 9](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf), Theorem 9.4.4 (automorphism orders). Cambridge University Press edition, 2012 (not read; unverified).
- Luca De Feo, *Mathematics of Isogeny Based Cryptography*, lecture notes, [arXiv:1711.04062v1](https://arxiv.org/pdf/1711.04062v1), §13, Problem 5 and the paragraph that follows (collision interpretation).
- Original reference: Denis X. Charles, Eyal Z. Goren and Kristin E. Lauter, [Cryptographic Hash Functions from Expander Graphs](https://doi.org/10.1007/s00145-007-9002-x), *Journal of Cryptology* 22 (2009), 93–113, Proposition 1, Problems 1 and 2 and Theorem 1 with its proof (not read; unverified).
