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

This node is still to be broken down. Its counterparts, for towers indexed from $0$, are
`LimOne.limOne`, the cokernel of the map of 2, `LimOne.differenceMap`, whose kernel
`LimOne.mem_ker_differenceMap_iff` identifies with the compatible families, and
`LimOne.subsingleton_limOne`, the triviality of that cokernel when every transition map is
surjective, through the surjectivity of the map, `LimOne.differenceMap_surjective`; they are in
`MathlibExt/Algebra/Homology/LimOne.lean`, after Lemma 15.88.1, items (2) and (3).
`LimOne.subsingleton_limOne_of_isMittagLeffler`, in `MathlibExt/Algebra/Homology/LimOneMittagLeffler.lean`,
is that triviality for every tower satisfying `LimOne.IsMittagLeffler`, the condition that the images of
the maps $A_{n+k} \to A_n$ stabilize (Stacks, Definition 10.86.1), after Lemma 15.88.1, item (3). A good expansion
states and links:

- the identification of $R\varprojlim A_n$ with the complex of 2, that is, of $R^1\varprojlim A_n$
  with `LimOne.limOne` and of $\varprojlim A_n$ with the kernel of `LimOne.differenceMap`, together
  with $R^p\varprojlim A_n = 0$ for $p \ge 2$, which is 1: systems with surjective transition maps,
  which are Mittag-Leffler, are right acyclic for $\varprojlim$ (the proof of Lemma 15.88.1, through
  Homology, Lemma 12.31.3, and Derived Categories, Lemma 13.15.6), and $(A_n)$ is the kernel in the
  short exact sequence $0 \to (A_n) \to (B_n) \to (C_n) \to 0$ of that proof, with
  $B_n = A_n \oplus A_{n-1} \oplus \dots \oplus A_1$ and $C_n = A_{n-1} \oplus \dots \oplus A_1$ and
  the projections as transition maps; for surjective transition maps, 3 is then
  `LimOne.subsingleton_limOne`;
- 3 for Mittag-Leffler systems in general, which the same proof gives: through 2 it is
  `LimOne.subsingleton_limOne_of_isMittagLeffler`, as 3 for surjective transition maps is
  `LimOne.subsingleton_limOne`; the computation of first pro-étale cohomology in this folder does
  not use this generality;
- the extension of $R\varprojlim$ to the unbounded derived category (Derived Categories, Lemma
  13.32.2).

## Sources

- The Stacks Project, Section 15.88, <https://stacks.math.columbia.edu/tag/07KV>, Tag 07KW (Lemma
  15.88.1) and its proof, <https://stacks.math.columbia.edu/tag/07KW>.
