# Bounds on powers of the difference between the identity and the antipode square

Let $k$ be a commutative ring with identity. Let $H=\bigoplus_{i\ge0} H_i$ be a connected graded Hopf algebra over $k$, with unit $1_H$, comultiplication $\Delta$ and antipode $S$. The grading is the ordinary one: the structure maps preserve total degree, the unit identifies $k$ with $H_0$, and the tensor product multiplication has no grading signs. Assume that $ab=ba$ whenever $a,b\in H_1$.

In the ring of $k$-linear endomorphisms of $H$ put $D=\mathrm{id}_H-S^2$, where $S^2=S\circ S$; powers of $D$ also mean composition. Write $H_{\le u}=\bigoplus_{i=0}^u H_i$. The primitive submodule is

$$
\operatorname{Prim} H=\{x\in H:\Delta(x)=1_H\otimes x+x\otimes 1_H\},
$$

where the tensors are over $k$. Then:

**(a)** $D(H_2)=0$.

**(b)** For every integer $u>2$ one has both

$$
D^{u-2}(H_{\le u})\subseteq\operatorname{Prim}H,\qquad
\big((\mathrm{id}_H+S)\circ D^{u-2}\big)(H_{\le u})=0.
$$

**(c)** For every integer $u>1$ one has $D^{u-1}(H_{\le u})=0$.

## Depends on

- [Commutative ring with identity: a ring whose multiplication is commutative and has an identity element 1](../../../../rings-and-fields/commutative-ring-with-identity.md) describes the base $k$, not the multiplication of $H$; the commutation hypothesis on $H$ is confined to degree one.
- The algebra grading (`GradedAlgebra`) decomposes the underlying module and adds degrees under multiplication; for the Hopf grading, $\Delta(H_i)\subseteq\bigoplus_{r+s=i}H_r\otimes_k H_s$ and the counit vanishes in positive degree (Grinberg, §1, p. 305; §2.4, p. 312).
- The coproduct equality defining a primitive element is `Bialgebra.isPrimitiveElem_iff_comul_eq_tmul_add_tmul` over a ring (Definition 2.11, p. 311); [Comultiplication of the antipode](../comultiplication-of-the-antipode/comul-antipode.md) explains why applying $S$ twice preserves the coproduct without a tensor swap.

## Proof depends on

- Lemma 3.4 (pp. 326–327) puts $w=\Delta(x)-1_H\otimes x-x\otimes1_H$ in $H_1\otimes_k H_1$ for $x\in H_2$ and gives $S(ab)=ba$ for the degree-one factors of its simple tensors.
- By Lemma 2.12 (p. 311), $S$ fixes the unit and negates primitives, including elements of $H_1$; the antipode identity therefore gives $S(x)=m(w)-x$ with $m$ the multiplication, and the commutation hypothesis gives $S(m(w))=m(w)$, proving (a) (pp. 328–330).
- Corollary 2.16 (p. 313) applied with $p=2$ uses (a) as its sole degree condition and yields (b) and (c) for the indicated filtered pieces.

## Expansion

Formalize the operator $D$ and the partial sums of the grading, then prove the degree-two identity and the two bounds on the partial sums under the degree-one commutation hypothesis.

## Related results

- [Trace series of the antipode](https://github.com/facebookresearch/atlas-lean/blob/8c3272348e6e6b6e30bd92c73e773b9a725a72ab/graph/roadmap/Algebra/associative-algebras/antipode-of-a-hopf-algebra/trace-series-of-the-antipode.md) ([#48800](https://github.com/facebookresearch/atlas-lean/pull/48800)) concerns the traces on the individual graded pieces, rather than annihilating powers of $D$.

## Sources

- Darij Grinberg, [*On the square of the antipode in a connected filtered Hopf algebra*](https://doi.org/10.46298/cm.10431), *Communications in Mathematics* **31** (2023), no. 1, 303–331. The text of [arXiv:2109.02101v3](https://arxiv.org/abs/2109.02101v3) uses the printed pagination: §1, pp. 304–305; Definition 2.11 and Lemma 2.12, p. 311; §2.4 and Corollary 2.17(a)–(c), pp. 312–313; Lemma 3.4, pp. 326–327; proof of Corollary 2.17, pp. 328–330. Grinberg recalls the earlier general exponent from Aguiar and Lauve and its refinement by Aguiar and Mahajan (pp. 303–304, 313).
