# Convergence of degreewise bounded exact couples

In an abelian category let $D_q^n,C_q^n$ be objects for all integers $n,q$. Suppose that for
each $q$ there is a long exact sequence

$$
\cdots\longrightarrow D_{q-1}^n\xrightarrow{i}D_q^n\xrightarrow{j}C_q^n
\xrightarrow{k}D_{q-1}^{n+1}\xrightarrow{i}D_q^{n+1}\longrightarrow\cdots.
$$

For each $n$ let $u_q^n:D_q^n\to A^n$ satisfy $u_q^n\circ i=u_{q-1}^n$. Assume that
$D_q^n=0$ for sufficiently small $q$ and $u_q^n$ is an isomorphism for sufficiently large
$q$, with both bounds allowed to depend on $n$.

Set $E_2^{p,q}=C_q^{p+q}$. Use the derived-couple convention: the differential is
$j\circ k$ at each stage, and the next couple has $D'=\operatorname{im}i$ and
$E'=H(E,j\circ k)$. Its maps are the restriction of $i$, the map from $D'$ to $E'$
induced by $j$ through $D\twoheadrightarrow D'$, and the map from $E'$ to $D'$ induced
by $k$ on cycles.

The resulting spectral sequence converges to $A^{p+q}$ for the finite increasing filtration
$F_q A^n=\operatorname{im}u_q^n$.
Specifically, $d_r$ has bidegree $(r,1-r)$ for $r\ge2$. At each $(p,q)\in\mathbb Z^2$ the
incoming and outgoing differentials eventually vanish, and for $n=p+q$ the stable term is

$$
E_\infty^{p,q}\cong F_q A^n/F_{q-1} A^n.
$$

The pages and this identification are natural for degree-preserving maps of the families
$D,C,A$ commuting with $i,j,k,u$.

## Expansion

- Exactness and functoriality of the derived couple in an arbitrary abelian category.
- The identification of the $D$-terms after $t\ge0$ derivations with the images of
  $D_q^n\to D_{q+t}^n$.

## Depends on

- [Abelian categories](../../additive-and-abelian-categories/abelian-categories/statement.md)
- [Exactness as equality of image and kernel](../../homological-algebra/complexes-and-homology/exact-sequences-and-diagram-lemmas/exactness-as-equality-of-image-and-kernel/statement.md)
- [Exact couples](../../homological-algebra/spectral-sequences/exact-couples.md),
  the derived-couple construction for abelian groups
- [Spectral sequence pages and indexing](../../homological-algebra/spectral-sequences/pages-and-indexing.md)

## Proof depends on

- [The refinement test for epimorphisms](../../additive-and-abelian-categories/subobjects-images-and-serre-subcategories/the-refinement-test-for-epimorphisms/statement.md)
- [Exactness of the image, cycles and homology sequence](../../homological-algebra/complexes-and-homology/short-complexes-and-their-homology/canonical-cycles-image-and-homology-sequences/image-cycles-homology-ses-short-exact.md)

## Sources

- Mathlib, [`CategoryTheory.E₂CohomologicalSpectralSequence`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Algebra/Homology/SpectralSequence/Basic.lean#L113), for the indexing convention only. The convergence theorem is derived here.
