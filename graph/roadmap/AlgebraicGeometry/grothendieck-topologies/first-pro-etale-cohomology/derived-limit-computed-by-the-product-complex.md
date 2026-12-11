# The derived limit of an inverse system of abelian groups is computed by the product complex

Let $\mathrm{Ab}(\mathbb{N})$ be the abelian category of inverse systems $(A_n)_{n \ge 1}$ of abelian
groups, with transition maps $f_{n+1} \colon A_{n+1} \to A_n$. The functor
$\varprojlim \colon \mathrm{Ab}(\mathbb{N}) \to \mathrm{Ab}$ has a right derived functor
$R\varprojlim \colon D^+(\mathrm{Ab}(\mathbb{N})) \to D^+(\mathrm{Ab})$; write
$R^p\varprojlim = H^p \circ R\varprojlim$. For every inverse system $(A_n)$:

1. $R^p\varprojlim A_n = 0$ for $p > 1$;
2. $R\varprojlim A_n$ is represented by the complex
   $\prod_n A_n \to \prod_n A_n$, $(x_n) \mapsto (x_n - f_{n+1}(x_{n+1}))$, in degrees $0$ and $1$,
   so that $\varprojlim A_n$ is the kernel of this map and $R^1\varprojlim A_n$ its cokernel.

This is the Stacks Project's Lemma 15.88.1, items (1) and (2), with $R\varprojlim$ on the bounded
below derived category, where the proof first obtains it. For towers indexed from $0$, the cokernel
of 2 is [The first derived limit of a tower](../../../RepresentationTheory/group-cohomology/profinite-group-cohomology/continuous-cochain-cohomology/first-derived-limit-of-a-tower.md).

## Expansion

This node is still to be broken down. A good expansion states and links:

- Derived Categories, Proposition 13.16.8, item (1): for an additive functor $F$ of abelian
  categories such that every object injects into an object acyclic for $RF$, $RF$ is defined on all
  of $K^+$, giving an exact functor $RF \colon D^+ \to D^+$, and "any bounded below complex
  $A^\bullet$ whose terms are acyclic for $RF$ computes $RF$"; with its proof. With
  [Every inverse system of abelian groups is a subsystem of a Mittag-Leffler system](inverse-systems-embed-in-mittag-leffler-systems.md)
  and
  [Mittag-Leffler inverse systems are acyclic for the limit](mittag-leffler-systems-are-acyclic-for-the-limit.md)
  it gives $R\varprojlim$ on $D^+(\mathrm{Ab}(\mathbb{N}))$ ("This already implies that $RF$ is
  defined on $D^+(\textit{Ab}(\mathbf{N}))$", the proof of Lemma 15.88.1);
- the resolution $0 \to (A_n) \to (B_n) \to (C_n) \to 0$ of
  [Every inverse system of abelian groups is a subsystem of a Mittag-Leffler system](inverse-systems-embed-in-mittag-leffler-systems.md),
  whose last two terms are acyclic, so that $R\varprojlim A_n$ is represented by
  $\varprojlim_n B_n \to \varprojlim_n C_n$, and the identifications
  $\varprojlim_n B_n = \prod_n A_n$ and $\varprojlim_n C_n = \prod_n A_n$ under which this map is the
  map of 2 ("we conclude that (2) holds (by proposition reference above) which also implies (1)").

Its counterparts, for towers indexed from $0$, are `LimOne.limOne`, the cokernel of the map of 2,
and `LimOne.differenceMap`, whose kernel `LimOne.mem_ker_differenceMap_iff` identifies with the
compatible families; they are in `MathlibExt/Algebra/Homology/LimOne.lean`.

## Proof depends on

- [Every inverse system of abelian groups is a subsystem of a Mittag-Leffler system](inverse-systems-embed-in-mittag-leffler-systems.md),
  for the resolution by Mittag-Leffler systems
- [Mittag-Leffler inverse systems are acyclic for the limit](mittag-leffler-systems-are-acyclic-for-the-limit.md),
  for the acyclicity of its terms

## Sources

- The Stacks Project, Section 15.88, <https://stacks.math.columbia.edu/tag/07KV>, Tag 07KW
  (Lemma 15.88.1), items (1) and (2), and its proof, <https://stacks.math.columbia.edu/tag/07KW>.
- The Stacks Project, Tag 05TA (Derived Categories, Proposition 13.16.8) and its proof,
  <https://stacks.math.columbia.edu/tag/05TA>.
