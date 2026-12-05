# Rational free powers are symmetric on additive operations

The canonical primitive inclusion induces

$$\operatorname{Sym}_{E_*}(\Gamma^q\otimes_{E_0}L_q)\otimes\mathbb Q\xrightarrow{\sim}T(L_q)\otimes\mathbb Q.$$

Here Sym uses graded signs, and the base E0⊗Q need not be a field.

## Proof sketch

The primitive equation is the kernel of the reduced coproduct. Flat rationalization preserves this kernel, which identifies the primitives $P$ of $H=T(L_q)\otimes\mathbb Q$ with $(\Gamma^q\otimes_{E_0}L_q)\otimes\mathbb Q$. Here multiplication is given by the fold and coproduct by the additive diagonal. The external weight-zero summand is the coefficient unit. Put $J=\mathrm{id}-\eta\epsilon$ and $e=\log_*(\mathrm{id})=\sum_{r=1}^m(-1)^{r-1}J^{*r}/r$ on weight $m$. The bound follows because a coproduct into more than $m$ factors has a weight-zero factor in each summand. The two maps $h\mapsto h\otimes1$ and $h\mapsto1\otimes h$ commute under convolution and multiply to $\Delta$, so taking logarithms gives $\Delta e(h)=e(h)\otimes1+1\otimes e(h)$. Likewise the commuting maps $x\otimes y\mapsto x\epsilon(y)$ and $x\otimes y\mapsto\epsilon(x)y$ multiply to multiplication; their logarithms give $e(xy)=e(x)\epsilon(y)+\epsilon(x)e(y)$. Moreover $e$ fixes primitives. The convolution exponential of $H\xrightarrow{e}P\to\operatorname{Sym}(P)$ is multiplicative by the binomial identity and this product formula. Composing it with the canonical symmetric-algebra map gives $\exp_*(\log_*(\mathrm{id}))=\mathrm{id}$; the opposite composite fixes the primitive generators. The convolution identities use the Koszul symmetry and are finite in every weight.

## Depends on

- [Graded additive-operation weights are finite free](graded-operation-weights-finite-free.md)
- [The monoidal coherence of algebraic approximation](../algebraic-approximation/approximation-monoidal-coherence.md)

## Proof depends on

- [The weight laws of the power-approximation monad](../algebraic-approximation/power-approximation-weight-laws.md)
- [The even free-power coefficient Hopf algebra is polynomial](even-generator-free-power-polynomial-algebra.md)
- [The odd free-power coefficient Hopf algebra is exterior](odd-generator-free-power-exterior-hopf-algebra.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Proposition 7.3 and its primitive comparison, p. 358 (arXiv v2 Proposition 7.4).
