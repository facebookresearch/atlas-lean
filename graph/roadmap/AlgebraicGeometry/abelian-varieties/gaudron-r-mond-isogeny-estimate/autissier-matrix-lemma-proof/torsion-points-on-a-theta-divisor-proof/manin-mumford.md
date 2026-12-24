# Raynaud's theorem on torsion points (Manin–Mumford)

Let $k$ be a number field with algebraic closure $\bar k$, and let $A$ be an
[abelian variety](../../../abelian-schemes/abelian-scheme.md) over $k$. Write $T$ for the subgroup
of points of finite order in $A(\bar k)$. Let $X$ be a closed subvariety of $A_{\bar k}$, not
necessarily irreducible.

There exist an integer $r \ge 0$, [abelian subvarieties](../../../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md)
$B_1, \ldots, B_r$ of $A_{\bar k}$ and points $t_1, \ldots, t_r \in T$ such that each translate
$t_i + B_i$ is contained in $X$ and

$$
X(\bar k) \cap T = \bigcup_{i=1}^{r} \bigl((t_i + B_i(\bar k)) \cap T\bigr).
$$

The family may be empty, and the trivial subgroup is allowed as a $B_i$.

## Depends on

- [Abelian scheme](../../../abelian-schemes/abelian-scheme.md), for abelian varieties over a field
- [Quotient of an abelian variety by an abelian subvariety](../../../rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md),
  for the definition of an abelian subvariety

## Proof depends on

- [A symmetric very ample line bundle on an abelian variety](../../../rigidity-line-bundles-and-duality/isogenies-over-a-field/symmetric-very-ample-line-bundle.md)
- [The Néron–Tate height of an abelian variety over a number field](../../../abelian-arithmetic-heights/neron-tate-height.md),
  for the vanishing of the height on torsion points over finite extensions of $k$
- [Zhang's theorem: the Bogomolov conjecture for abelian varieties](../../../../arithmetic-geometry/arakelov-surfaces-and-bogomolov/equidistribution-and-bogomolov-conjecture/zhang-bogomolov-conjecture-for-abelian-varieties.md),
  for the case of an irreducible subvariety with Zariski-dense torsion

## Sources

- R. Pink and D. Roessler, *On Hrushovski's proof of the Manin-Mumford conjecture*, Proceedings of
  the International Congress of Mathematicians, Beijing 2002, vol. I, 539–546;
  [authors' version of 13 September 2002](https://people.math.ethz.ch/~pink/ftp/PR1.pdf),
  §1, Theorem 1.1 and the paragraph following it, p. 1 (finite cover by translates contained in
  the subvariety and attribution to Raynaud).
- S.-W. Zhang, *Small Points and Arakelov Theory*, Documenta Mathematica, Extra Volume ICM 1998,
  II, 217–225, [§1, Theorem A and Remark 1, p. 218](https://web.math.princeton.edu/~shouwu/publications/spat.pdf)
  (the torsion translates in the dense case and the implication from Bogomolov).
- T. Scanlon, *Uniformity in Diophantine Geometry*, Séminaire Bourbaki, no. 1226, June 2024,
  [§2.2, Theorems 2.6 and 2.7 and the paragraph following Theorem 2.7, pp. 1226–10 to 1226–11](https://math.berkeley.edu/~scanlon/papers/bourbaki-1226.pdf)
  (the deduction by Noetherian induction).
