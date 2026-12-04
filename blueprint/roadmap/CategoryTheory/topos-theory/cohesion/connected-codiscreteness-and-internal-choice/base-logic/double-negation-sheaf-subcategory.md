# Double-negation sheaf subcategory

Let $\mathcal E$ be an elementary topos. Its **double-negation sheaf subcategory**
$\mathcal E_{\neg\neg}$ is the full subcategory on objects $F$ such that, for every
mono $m:A\hookrightarrow B$ whose subobject in $B$ has pseudocomplement $0$, precomposition
induces a bijection

$$
m^*:\operatorname{Hom}_{\mathcal E}(B,F)\longrightarrow
\operatorname{Hom}_{\mathcal E}(A,F).
$$

The inclusion is the full-subcategory inclusion into $\mathcal E$. The monos in the
condition are double-negation-dense: $\neg\neg A=B$, equivalently $\neg A=0$ in
$\operatorname{Sub}_{\mathcal E}(B)$. This gives the concrete category needed by the
codiscrete-inclusion theorems, not a second definition of the Lawvere–Tierney operator.

## Depends on

- [Elementary topos](../../../elementary-toposes/is-topos.md)

## Proof depends on

## Sources

- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992,
  §V.2, definition of a sheaf by unique extension across dense monomorphisms;
  §VI.1, Theorem 3, specializing that category to double negation.
