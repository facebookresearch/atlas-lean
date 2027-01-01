# Unique natural splitting of the two curve weights

Let $p$ be a prime and $K$ a complete discretely valued field of characteristic
zero with perfect residue field of characteristic $p$. Write $C$ for the
completion of an algebraic closure $\overline K$ and $G_K$ for the absolute
Galois group of $K$. Let $X$ be a smooth proper geometrically connected curve
over $K$.

In the [degree-one Hodge–Tate extension](the-degree-one-hodgetate-extension-of-a-smooth-proper-curve.md)

$$
0\longrightarrow A_X\xrightarrow{\iota_X} E_X\xrightarrow{q_X} B_X\longrightarrow 0
$$

there is a unique $C$-linear $G_K$-equivariant section $s_X:B_X\to E_X$
of $q_X$. Thus $q_Xs_X=\mathrm{id}_{B_X}$, and the map
$(a,b)\mapsto\iota_X(a)+s_X(b)$ gives the Hodge–Tate decomposition

$$
\bigl(C\otimes_K H^1(X,\mathcal O_X)\bigr)\oplus
\bigl(C(-1)\otimes_K H^0(X,\Omega^1_{X/K})\bigr)
\xrightarrow{\;\sim\;}
C\otimes_{\mathbb Q_p} H^1_{\mathrm{\acute{e}t}}(X_{\overline K},\mathbb Q_p).
$$

The action on the two summands is through $C$ and its inverse cyclotomic
twist $C(-1)$, respectively. On the right the action is diagonal. Uniqueness
concerns the section of this exact sequence, not an arbitrary isomorphism
of the two sides.

For every $K$-morphism $f:X'\to X$ between such curves, in particular every
dominant one, the induced pullbacks satisfy

$$
f_E^*s_X=s_{X'}f_B^*.
$$

Here $f_E^*$ is induced by étale pullback and $f_B^*$ by pullback of
differentials. The decomposition is natural even when the genera differ.

## Depends on

- [The degree-one Hodge–Tate extension of a smooth proper curve](the-degree-one-hodgetate-extension-of-a-smooth-proper-curve.md), for the spaces, actions and pullbacks

## Proof depends on

- [Linear maps on finite-dimensional spaces are continuous](../../../../Topology/topological-modules/linear-maps-on-finite-dimensional-spaces-are-continuous.md)
- [Degree-one continuous cohomology](../../../../RepresentationTheory/group-cohomology/continuous-cohomology/h1-iso/h1-equiv.md), using the underlying $K$-linear action
- [Tate–Sen theorem on the Galois cohomology of $C(i)$](../../../../NumberTheory/algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/tate-sen-theorem.md), for $H^1_{\mathrm{cont}}(G_K,C(1))=0$ and $C(1)^{G_K}=0$

## Expansion

Distinguish the obstruction to an equivariant section from the ambiguity
between two sections and the compatibility of sections on different curves.

## Sources

The splitting and its naturality are derived here from the extension and
Tate–Sen. The reference gives context for Faltings's Hodge–Tate decomposition.

- Olivier Brinon and Brian Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version,
  2009), <https://math.stanford.edu/~conrad/papers/notes.pdf>: Theorem 2.2.3, p. 13, for smooth proper schemes over a
  $p$-adic field and all degrees (not read; unverified).
