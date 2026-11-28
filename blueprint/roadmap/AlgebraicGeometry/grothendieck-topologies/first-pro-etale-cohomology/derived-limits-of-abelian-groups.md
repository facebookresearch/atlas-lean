# Derived limits of inverse systems of abelian groups

Let $\mathrm{Ab}(\mathbb{N})$ be the abelian category of inverse systems $(A_n)_{n \ge 1}$ of abelian
groups, with transition maps $f_{n+1} \colon A_{n+1} \to A_n$. The functor
$\varprojlim \colon \mathrm{Ab}(\mathbb{N}) \to \mathrm{Ab}$ has a right derived functor
$R\varprojlim \colon D(\mathrm{Ab}(\mathbb{N})) \to D(\mathrm{Ab})$; write
$R^p\varprojlim = H^p \circ R\varprojlim$. For every inverse system $(A_n)$:

1. $R^p\varprojlim A_n = 0$ for $p > 1$;
2. $R\varprojlim A_n$ is represented by the complex
   $\prod_n A_n \to \prod_n A_n$, $(x_n) \mapsto (x_n - f_{n+1}(x_{n+1}))$, in degrees $0$ and $1$,
   so that $R^1\varprojlim A_n$ is the cokernel of this map;
3. if $(A_n)$ satisfies the Mittag-Leffler condition, in particular if every transition map is
   surjective, then $R^1\varprojlim A_n = 0$.

This is the Stacks Project's Lemma 15.88.1, items (1) to (3). For surjective transition maps, 3
also follows from 2: given $(y_n)$, put $x_1 = 0$ and choose $x_{n+1}$ with
$f_{n+1}(x_{n+1}) = x_n - y_n$.

## Expansion

This node is still to be broken down. A good expansion states and links:

- that Mittag-Leffler systems are acyclic for $\varprojlim$, from the vanishing of the first
  derived functor on them (the proof of Lemma 15.88.1, through Homology, Lemma 12.31.3, and Derived
  Categories, Lemma 13.15.6);
- the embedding of an inverse system into the Mittag-Leffler system
  $B_n = A_n \oplus A_{n-1} \oplus \dots \oplus A_1$, with transition maps the projections, and the
  short exact sequence $0 \to (A_n) \to (B_n) \to (C_n) \to 0$ with
  $C_n = A_{n-1} \oplus \dots \oplus A_1$, which give 1 and 2;
- the extension of $R\varprojlim$ to the unbounded derived category (Derived Categories, Lemma
  13.32.2).

## Sources

- The Stacks Project, Section 15.88, <https://stacks.math.columbia.edu/tag/07KV>, Tag 07KW (Lemma
  15.88.1) and its proof, <https://stacks.math.columbia.edu/tag/07KW>.
