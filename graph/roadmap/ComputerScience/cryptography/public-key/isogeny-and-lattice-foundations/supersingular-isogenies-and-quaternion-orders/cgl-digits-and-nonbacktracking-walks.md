# Digits encode admissible nonbacktracking CGL walks

Fix distinct primes $p$ and $\ell$ with $p\equiv 1\pmod{12}$. Put $k=\overline{\mathbb{F}}_p$ and let $V$ be the set of supersingular $j$-invariants over $k$. Fix a representative curve $E_j$ over $k$ for each $j\in V$, a start vertex $j_0\in V$, a [CGL step labeling](cgl-step-labelings.md) at $j_0$, and an integer $n\ge 1$. Write $D=\{0,\ldots,\ell-1\}$ for the alphabet and $S_j$ for the set of order-$\ell$ subgroups of $E_j(k)$.

A length-$n$ edge walk from $j_0$ records $v_0=j_0$ and a subgroup $H_i\in S_{v_{i-1}}$ at each step $1\le i\le n$. Its next vertex is $v_i=j(E_{v_{i-1}}/H_i)$. To identify the reverse edge, compose the quotient isogeny with an isomorphism from $E_{v_{i-1}}/H_i$ to $E_{v_i}$, obtaining $\psi_i\colon E_{v_{i-1}}\to E_{v_i}$. Write $\widehat{\psi_i}$ for its dual and $B_i=\ker\widehat{\psi_i}$ for the subgroup of geometric points of its kernel. The walk is admissible if $H_1\in\operatorname{im}(\lambda_{\mathrm{start}})$ and $H_{i+1}\ne B_i$ for all $1\le i<n$. For $n=1$ only the first-edge condition applies. Edges with the same endpoint are still distinguished by their kernels.

The map $\operatorname{walk}_n$ that reads a word $(d_1,\ldots,d_n)\in D^n$ by setting

$$
H_1=\lambda_{\mathrm{start}}(d_1),\qquad H_{i+1}=\lambda_{v_i,B_i}(d_{i+1})\quad(1\le i<n)
$$

is a well-defined bijection from $D^n$ onto the admissible length-$n$ edge walks from $j_0$.

## Proof

The quotient by each $H_i$ gives a supersingular vertex of the graph, and its $j$-invariant determines its isomorphism class over $k$. The identity $\widehat{\psi_i}\circ\psi_i=[\ell]$, where $[\ell]$ means multiplication by $\ell$, gives $B_i=\psi_i(E_{v_{i-1}}[\ell])$: a point in $B_i$ lifts under $\psi_i$, and every such lift is killed by $[\ell]$. Conversely the image of any $\ell$-torsion point is killed by the dual. Since the source torsion has order $\ell^2$ and the restriction of $\psi_i$ to it has kernel $H_i$ of order $\ell$, the image has order $\ell$. Changing the chosen isomorphism postcomposes $\psi_i$ with an automorphism of $E_{v_i}$. Both possible automorphisms, $[1]$ and $[-1]$, fix every subgroup setwise, so $B_i$ does not change.

Reading a word therefore determines each successive edge and excludes exactly its reverse at the next step. Conversely, recover the first digit from $H_1$ by inverting $\lambda_{\mathrm{start}}$ on its image. For each $1\le i<n$, the edge at step $i$ determines $B_i$, and $H_{i+1}\ne B_i$ allows one to recover $d_{i+1}$ uniquely by inverting $\lambda_{v_i,B_i}$. These rules recover each word from its decoded walk and reproduce each admissible walk from its recovered word.

## Depends on

- [Supersingular l-isogeny graphs](supersingular-isogeny-graph.md)
- [Step labelings for the Charles–Goren–Lauter walk](cgl-step-labelings.md)
- [Every finite subgroup is the kernel of a separable isogeny](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/separable-isogeny-with-prescribed-kernel.md)
- [Existence and uniqueness of the dual isogeny](../../../../../AlgebraicGeometry/elliptic-curves/isogenies-and-endomorphisms/isogenies-of-elliptic-curves/dual-isogeny.md)

## Proof depends on

- [Supersingular elliptic curves and isogenies](supersingular-curves.md)
- [Supersingular curves have only the automorphisms plus or minus one when p is 1 mod 12](../../../../../AlgebraicGeometry/elliptic-curves/elliptic-curves-over-finite-fields/supersingular-elliptic-curves/supersingular-automorphisms-when-p-is-one-mod-twelve.md)

## Remarks

The bijection makes explicit the inverse of the edge-reading rule in De Feo's Section 13 under the stated first-step convention. It recovers a word from its entire edge walk, not from the final vertex alone. The cited version is an unrefereed arXiv version of the lecture notes.

## Sources

- Luca De Feo, [Mathematics of Isogeny Based Cryptography](https://arxiv.org/html/1711.04062v1) (2017), Section 1, Proposition 4; Section 2, Proposition 6 and Theorem 7; Section 11, Theorem 47(3); and Section 13, opening construction and Figure 10.
