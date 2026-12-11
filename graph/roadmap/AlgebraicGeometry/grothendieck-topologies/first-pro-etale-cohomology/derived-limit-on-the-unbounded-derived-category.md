# The derived limit on the unbounded derived category

Let $\mathrm{Ab}(\mathbb{N})$ be the abelian category of inverse systems of abelian groups, and
$R\varprojlim \colon D^+(\mathrm{Ab}(\mathbb{N})) \to D^+(\mathrm{Ab})$ the right derived functor of
[The derived limit of an inverse system of abelian groups is computed by the product complex](derived-limit-computed-by-the-product-complex.md).
An inverse system $(A_n)$ is *right acyclic for $\varprojlim$* when $R^p\varprojlim A_n = 0$ for
every $p > 0$, that is, when $R^1\varprojlim A_n = 0$.

1. $\varprojlim$ has a right derived functor
   $R\varprojlim \colon D(\mathrm{Ab}(\mathbb{N})) \to D(\mathrm{Ab})$ on the unbounded derived
   category, extending the one on $D^+(\mathrm{Ab}(\mathbb{N}))$.
2. Every object $K^\bullet$ of $D(\mathrm{Ab}(\mathbb{N}))$ is quasi-isomorphic to a complex whose
   terms are right acyclic for $\varprojlim$.
3. If each term $K^p = (K^p_n)_{n \ge 1}$ of a complex $K^\bullet$ of inverse systems is right
   acyclic for $\varprojlim$, that is, $R^1\varprojlim_n K^p_n = 0$, then $R\varprojlim K^\bullet$ is
   represented by the complex whose term in degree $p$ is $\varprojlim_n K^p_n$.

This is the Stacks Project's Lemma 15.88.1: its right derived functor
$R\varprojlim \colon D(\textit{Ab}(\mathbf{N})) \to D(\textit{Ab})$, and its items (4) and (5).

## Expansion

This node is still to be broken down. The Stacks Project's proof of Lemma 15.88.1 leaves these
statements to Derived Categories, Lemma 13.32.2: "Finally, this implies by Derived Categories,
Lemma 13.32.2 that $R\lim$ is in fact defined on all of $D(\textit{Ab}(\mathbf{N}))$. In fact, the
proof of Derived Categories, Lemma 13.32.2 proceeds by proving assertions (4) and (5)." A good
expansion states and links:

- Derived Categories, Lemma 13.32.2, for a left exact functor $F$ of abelian categories such that
  every object is a subobject of an object right acyclic for $F$ and $R^nF = 0$ for some $n \ge 0$:
  $RF$ exists on the unbounded derived category, any complex of right acyclic objects computes it,
  and any complex is the source of a quasi-isomorphism into a complex of right acyclic objects; with
  its proof, through Derived Categories, Lemmas 13.32.1 and 13.14.15;
- its two hypotheses for $F = \varprojlim$: every inverse system is a subobject of a Mittag-Leffler
  system
  ([Every inverse system of abelian groups is a subsystem of a Mittag-Leffler system](inverse-systems-embed-in-mittag-leffler-systems.md)),
  which is right acyclic
  ([Mittag-Leffler inverse systems are acyclic for the limit](mittag-leffler-systems-are-acyclic-for-the-limit.md)),
  and $R^2\varprojlim = 0$, item 1 of
  [The derived limit of an inverse system of abelian groups is computed by the product complex](derived-limit-computed-by-the-product-complex.md).

## Depends on

- [The derived limit of an inverse system of abelian groups is computed by the product complex](derived-limit-computed-by-the-product-complex.md),
  for $R\varprojlim$ on $D^+(\mathrm{Ab}(\mathbb{N}))$ and $R^1\varprojlim$

## Sources

- The Stacks Project, Tag 07KW (Lemma 15.88.1), its statement, items (4) and (5), and its proof,
  <https://stacks.math.columbia.edu/tag/07KW>.
- The Stacks Project, Tag 07K7 (Derived Categories, Lemma 13.32.2) and its proof,
  <https://stacks.math.columbia.edu/tag/07K7>.
