# Endomorphisms of a product and their trace

Let $A$ and $B$ be abelian varieties over a field $K$ of characteristic zero. For $X_1=A$ and
$X_2=B$, let $i_j\colon X_j\to A\times B$ and $p_j\colon A\times B\to X_j$ be the standard
inclusion and projection (the other coordinate of $i_j$ is zero). All homomorphisms are group
homomorphisms defined over $K$.

The assignment $u \mapsto (p_i \circ u \circ i_j)_{1\le i,j\le 2}$ is an isomorphism of
$\mathbb Z$-algebras

$$\operatorname{End}_K(A\times B) \simeq
\begin{pmatrix}
\operatorname{End}_K(A) & \operatorname{Hom}_K(B,A) \\
\operatorname{Hom}_K(A,B) & \operatorname{End}_K(B)
\end{pmatrix},$$

where matrix multiplication uses composition of homomorphisms. If the diagonal blocks of $u$ are
$a$ on $A$ and $d$ on $B$, its [trace](endomorphism-trace.md) is

$$\operatorname{Tr}_{A\times B}(u) = \operatorname{Tr}_A(a) + \operatorname{Tr}_B(d).$$

The trace formula also holds after extending scalars to $\mathbb R$.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md)
- [Homomorphisms of abelian schemes and commutativity](../../homomorphisms-of-abelian-schemes.md)
- [Characteristic polynomial and trace of an abelian variety endomorphism](endomorphism-trace.md)

## Proof depends on

- [Homomorphisms of abelian schemes and commutativity](../../homomorphisms-of-abelian-schemes.md)
- [The degree polynomial gives the characteristic polynomial on the Tate module](characteristic-polynomial-on-the-tate-module.md)
- [Trace identities for endomorphisms of an abelian variety](endomorphism-trace-identities.md)

## Sources

- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108,
  <https://lmbp.uca.fr/~gaudron/art13.pdf>: §2, the decomposition after Lemme 2.3, pp. 2063–2064,
  and the trace calculation in the proof of Proposition 2.5, p. 2065.
