# Good choice of isomorphisms

Let $K$ be a field of characteristic zero, $A$ an
[abelian variety](../../abelian-schemes/abelian-scheme.md) of dimension $g$ over $K$, $L$ an ample
line bundle on $A$ that is
[symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md),
$[-1]^* L \cong L$ for the multiplication $[-1] \colon A \to A$ by $-1$, is rigidified at the origin
and defines a principal
[polarization](../../rigidity-line-bundles-and-duality/polarization.md), and $r > 0$ an even integer such that every point of $A$ of
order dividing $r^2$ is rational over $K$. For an integer $n \ge 1$ write $A_n(K)$ for the set of
$K$-rational points of $A$ of order dividing $n$; write $t_x$ for the translation by a point $x$,
and $[n] \colon A \to A$ for multiplication by an integer $n$.

A **good choice** of isomorphisms is a family $(i_x)_{x \in A_{r^2}(K)}$ of isomorphisms of line
bundles $i_x \colon t_x^* L^{\otimes r^2} \to L^{\otimes r^2}$ such that, for all $x, y \in
A_{r^2}(K)$, the composite

$$t_{x+y}^* L^{\otimes r^2} \cong t_x^* t_y^* L^{\otimes r^2} \xrightarrow{t_x^* i_y} t_x^*
L^{\otimes r^2} \xrightarrow{i_x} L^{\otimes r^2}$$

coincides with $i_{x+y}$ up to multiplication by an $r^2$-th root of unity.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-scheme.md)
- [Is Symmetric](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md)
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md)

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), read in
  arXiv:0907.1458v2, <https://arxiv.org/pdf/0907.1458v2>: §2.3.1, p. 7 (the data $K$, $A$, $L$,
  $r$ and $A_n(K)$), and p. 8 (the composite (1) and the definition of a good choice). The
  published version was not read, and the numbering of §2.3 (Lemma 2.4, Proposition 2.5) was not
  compared with it.
