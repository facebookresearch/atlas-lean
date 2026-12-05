# Graded spatial C*-tensor products

Let $A$ and $B$ be complex C*-algebras with specified
$\mathbb Z/2\mathbb Z$ gradings. Their graded spatial tensor product
$A\widehat\otimes_{\min}B$ is the spatial completion of the complex
algebraic tensor product with signed multiplication and involution. For
homogeneous $a,a'\in A$ and $b,b'\in B$, these operations satisfy

$$
 (a\widehat\otimes b)(a'\widehat\otimes b')
 =(-1)^{|b||a'|}aa'\widehat\otimes bb',
 \qquad
 (a\widehat\otimes b)^*
 =(-1)^{|a||b|}a^*\widehat\otimes b^*.
$$

If $\pi:A\to B(H)$ and $\rho:B\to B(K)$ are faithful graded
representations and $\Gamma_H$ is the grading operator on $H$, the spatial
representation on $H\otimes K$ acts on homogeneous tensors by

$$
 a\widehat\otimes b\longmapsto
 \pi(a)\Gamma_H^{|b|}\otimes\rho(b).
$$

## Construction

Use the underlying complex vector space $A\otimes_{\mathbb C}B$ with the
displayed signed operations. Equip it with the spatial operator norm from
the graded representations and complete. The grading assigns degree
$|a|+|b|$ modulo $2$ to $a\widehat\otimes b$; its homogeneous subspaces are
the closures of the spans of the elementary tensors of that degree.

## Depends on

- [Grading of a nonunital C*-algebra](../../../not-yet-classified/grading/cstar-grading.md)
- [Algebraic tensor carrier for two gradings](../../../not-yet-classified/algebraic-operations/algebraic-tensor-product.md)
- [Spatial C*-tensor products](spatial-cstar-tensor-product.md)

## Sources

- Bruce Blackadar, K-Theory for Operator Algebras, second edition, MSRI Publications 5, Cambridge University Press, 1998; slightly corrected author copy — [checked edition](https://bruceblackadar.com/Mathematics/book6.pdf), Definition 14.4.1 and its subsequent spatial-norm discussion, printed pp. 116–117.
