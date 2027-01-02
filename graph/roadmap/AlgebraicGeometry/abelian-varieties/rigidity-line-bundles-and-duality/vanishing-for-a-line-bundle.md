# Vanishing theorem for a line bundle on an abelian variety

Let $A$ be an abelian variety over a field $k$ and $L$ a line bundle on $A$. Let $K(L)$ be
the translation stabilizer of $L$. Its dimension is that of the closed locus of points $a$ of
$A$ for which $t_a^*L_{k(a)} \cong L_{k(a)}$, where $k(a)$ is the residue field, $L_{k(a)}$ is
the pullback to $A_{k(a)}$ and $t_a$ is translation by $a$ there.

If $\dim K(L) = 0$, the Zariski cohomology of $L$ is concentrated in a single degree and is
nonzero there. That is, there is an integer $i(L) \ge 0$ such that for every integer $r \ge 0$,

$$H^r(A,L) \ne 0 \quad\Longleftrightarrow\quad r = i(L).$$

## Expansion

Check the non-ample case against the sources. The finite kernel makes $\varphi_L$ an isogeny, so $\chi(L)^2=\deg\varphi_L>0$ gives at least one nonzero cohomology group. Extend to an algebraic closure, preserving the dimension of the stabilizer. The difference map bound excludes two distinct nonvanishing degrees there. Field extension preserves and reflects nonvanishing by flat base change and faithfulness.

## Depends on

- [Abelian scheme](../abelian-schemes/abelian-scheme.md), for abelian varieties over $k$
- [Line Bundle](../../schemes-and-morphisms/projective-varieties-and-ample-line-systems/line-bundle.md), for $L$
- [Theorem of the cube, theorem of the square and the seesaw principle](theorem-of-the-cube.md),
  for the stabilizer $K(L)$ in item 5
- [Cohomology](../../algebraic-curves/divisors-line-bundles-and-cohomology-of-curves/coherent-curve-linear-series/cohomology.md), for $H^r(A,L)$

## Proof depends on

- [Dual abelian variety](dual-abelian-variety.md), for the homomorphism $\varphi_L$ and the dimension of its target
- [Schemes of finite type over a field of dimension zero are finite](../../schemes-and-morphisms/schemes-and-varieties-over-a-field/dimension-zero-algebraic-scheme-is-finite.md),
  for finiteness of the stabilizer
- [Characterizations of isogenies of abelian varieties](isogenies-over-a-field/characterizations-of-isogenies.md),
  for the finite-kernel criterion in equal dimensions
- [The order of an isogeny kernel equals the degree](../gaudron-r-mond-isogeny-estimate/complete-reducibility/isogeny-kernel-order-equals-degree.md),
  for the degree as the order of the kernel
- [Degree of the homomorphism associated to a line bundle](degree-of-the-homomorphism-associated-to-a-line-bundle.md),
  for existence of a nonvanishing degree
- [Standard results of coherent cohomology on projective varieties](../../birational-geometry/standard-results-of-coherent-cohomology.md),
  for flat base change in item 2
- [Translation stabilizer and the kernel after field extension](translation-stabilizer-and-the-kernel-after-field-extension.md)
- [A cohomology bound along the difference map](cohomology-bound-along-the-difference-map.md)

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, §8, p. 34, and Theorem 11.1(c), p. 54.
- J. S. Milne, *Abelian Varieties*, revised 2 January 2022,
  <https://www.jmilne.org/math/xnotes/AVs.pdf>: Theorem 4.2(a), p. 6; §9, pp. 14–15, for the
  stabilizer locus; Theorem 13.3(c), p. 25.
