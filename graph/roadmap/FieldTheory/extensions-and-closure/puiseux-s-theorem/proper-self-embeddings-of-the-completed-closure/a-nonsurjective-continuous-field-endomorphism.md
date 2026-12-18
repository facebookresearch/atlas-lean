# A nonsurjective continuous endomorphism of a completed algebraic closure

Let $p$ be prime and let $k$ be any field of characteristic $p$. On $k((t))$ use the $t$-adic absolute value: fix $0<r<1$ and set $|f|=r^{\operatorname{ord}_t(f)}$ for each nonzero Laurent series $f$, where the order is its least exponent with nonzero coefficient. In particular $|t|=r$ and every nonzero constant in $k$ has absolute value $1$. Extend this absolute value to an algebraic closure of $k((t))$ and take its metric completion, denoted by $K$.

**Theorem (Kedlaya–Temkin, Theorem 1.2).** There is a continuous unital field homomorphism $\tau:K\to K$ such that

$$
\tau(a)=a\quad(a\in k),\qquad \tau(K)\subsetneq K.
$$

Thus $\tau$ is injective but not surjective. The field required to be fixed is $k$, not the entire Laurent series field. No perfectness assumption on $k$ is needed. The authors note on p. 2 that this theorem is a special case of Matignon–Reversat, Théorème 2, and give a proof for this case.

## Depends on

- The field $k((t))$ consists of formal series with integer exponents bounded below (`LaurentSeries`). [Every field has an algebraic closure](../../algebraic-closure-existence.md) applies to this field before the completion is taken.
- [Topology induced by an absolute value](../../../../NumberTheory/p-adic-numbers/absolute-values-on-fields/induced-topology.md) uses the metric $d(x,y)=|x-y|$. By [Absolute values in positive characteristic are nonarchimedean](../../../../NumberTheory/p-adic-numbers/absolute-values-on-fields/is-nonarchimedean-of-char-p.md), this distance satisfies the strong triangle inequality.
- In the terminology of Definition 2.1 an analytic field is complete for its multiplicative nonarchimedean absolute value. Here the algebraic closure embeds densely in its completion (`UniformSpace.Completion`), a [Complete uniform space](../../../../Topology/uniform-spaces/complete-space.md) for the extended metric.
- A [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md) pulls open sets back to open sets. For $\tau$ this refers to the absolute-value topology on both copies of $K$, and fixing $k$ means fixing its elements pointwise.

## Proof depends on

- The nested closed discs of p. 5 determine a type 4 point $z$ of the [Berkovich affine line and projective line](../../../../AlgebraicGeometry/nonarchimedean-geometry/berkovich-spaces/berkovich-affine-and-projective-line.md); in its completed residue field $L=\mathcal H(z)$, the coordinate $x$ topologically generates $L$ over $k((t))$, meaning that $k((t))(x)$ is dense as in Definition 2.2.
- Definition 2.3 completes the Kähler differentials for the largest seminorm making the universal derivation nonexpanding; on pp. 5–6, the vanishing of differentials of $p$th powers and [The differential of a polynomial in one variable](../../../../RingTheory/algebras-and-differentials/k-hler-differentials/differential-of-a-univariate-polynomial.md) bound the norm of $dt$ by quantities tending to zero, so $dt=0$ in the completed module.
- Lemma 2.4 and the comparison on p. 6 place $t$ in a completed algebraic closure of $k((x))$ but leave $x$ outside the completed algebraic closure of $k((t))$, giving a proper inclusion which becomes $\tau$ after identifying the two completed closures over $k$.

## Expansion

Formalize the proper inclusion produced by the nested discs and the differential estimate, then transport that inclusion across the identification of the completed fields.

## Related results

- [Unit slices characterize algebraic Hahn series in positive characteristic](https://github.com/facebookresearch/atlas-lean/blob/fe9d37e234341e881f7230d67ecd3cd28accdc89/graph/roadmap/FieldTheory/extensions-and-closure/puiseux-s-theorem/algebraicity-by-unit-slices/kedlaya-slice-criterion.md) tests algebraicity of a series; it does not classify endomorphisms of a completed field.
- [Continuous automorphisms of the one-variable perfect power series ring over a field](https://github.com/facebookresearch/atlas-lean/blob/aef2874b90360f193fc69423c5d0658feb656128/graph/roadmap/RingTheory/formal-power-series/lagrange-inversion-theorem/invertible-perfect-series-substitutions/ordinary-substitution-and-exponent-scaling.md) classifies invertible substitutions on a completed perfection rather than self-embeddings of a completed algebraic closure.

## Sources

- Kiran S. Kedlaya and Michael Temkin, *Endomorphisms of power series fields and residue fields of Fargues–Fontaine curves*, *Proceedings of the American Mathematical Society* **146** (2018), no. 2, 489–495. DOI: `10.1090/proc/13818`; Zbl 1414.12019. Locators for [arXiv:1506.00742v7](https://arxiv.org/pdf/1506.00742v7): Theorem 1.2 on p. 1, attribution to Matignon–Reversat on p. 2, Definitions 2.1–2.3 on pp. 2–3, Lemma 2.4 on pp. 3–4 and the proof of Theorem 1.2 on pp. 5–6.
