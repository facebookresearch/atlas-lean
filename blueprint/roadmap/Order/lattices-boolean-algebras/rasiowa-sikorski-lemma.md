# Rasiowa–Sikorski lemma

Let $P$ be a preorder, $p \in P$, and $(D_i)_{i \in \iota}$ a family of cofinal subsets of $P$
indexed by a countable (encodable) type $\iota$, where $D \subseteq P$ is *cofinal* if every
$x \in P$ has some $y \in D$ with $x \le y$. Fix, for each $i$ and $x$, an element
$\mathrm{above}_i(x) \in D_i$ with $x \le \mathrm{above}_i(x)$, and define a sequence
$(p_n)_{n \in \mathbb{N}}$ by $p_0 = p$ and $p_{n+1} = \mathrm{above}_i(p_n)$ if $n$ is the code of
$i \in \iota$, and $p_{n+1} = p_n$ if $n$ codes no element of $\iota$. Let

$$I = \{x \in P : \exists n\ x \le p_n\}.$$

Then $I$ is an ideal of $P$ (nonempty, downward closed and directed), and $I$ meets every $D_i$:
for each $i \in \iota$ there is $x \in D_i \cap I$. Moreover $p \in I$, which Mathlib states
separately as `Order.mem_idealOfCofinals`.

## Forcing reading

Applied to the order dual of a forcing notion $(P, \le, 1_P)$, cofinal sets are the dense sets of
forcing and ideals are filters (an ideal of the dual contains, with any element, every weaker
condition, so it contains $1_P$). So for every countable family of dense subsets of $P$ and every
$p \in P$ there is a filter containing $p$ that meets each of them. In particular, if $M$ is a
countable set (such as a countable transitive model of ZFC) containing $P$, there is an $M$-generic
filter containing $p$: the dense subsets of $P$ that belong to $M$ form a countable family. This
corollary is the existence of generic filters used in forcing over a countable ground model.

## Sources

- The mathlib Community, *mathlib4* at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842,
  `Order.sequenceOfCofinals`, `Order.idealOfCofinals`, `Order.mem_idealOfCofinals` and
  `Order.cofinal_meets_idealOfCofinals` ("This proves the Rasiowa–Sikorski lemma"),
  https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Order/Ideal.lean#L556-L602.
- Peter Koepke, *Models of Set Theory I*, lecture notes, University of Bonn, summer semester 2013,
  Section 9, Definition 53 and Theorem 54 (an $M$-generic filter through any condition, for a
  countable ground model $M$),
  <http://www.math.uni-bonn.de/ag/logik/teaching/2013SS/models_of_set_theory_1/Skript.pdf>.
