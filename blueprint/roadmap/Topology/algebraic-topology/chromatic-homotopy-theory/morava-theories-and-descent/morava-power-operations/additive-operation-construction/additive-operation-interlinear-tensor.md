# The interlinear tensor criterion

For the free operation algebra $P=[T(E_*)]_0$, use the right-action product $x\cdot(fg)=(x\cdot f)\cdot g$. The common-right-scalar tensor $\Gamma_{E_0}\otimes\Gamma_{E_0}$ embeds in $P\otimes_{E_0}P$ and identifies with operations additive in both variables. Within this tensor the interlinear operations are the elements on which the two *left* coefficient actions agree: equivalently $h(xc,y)=h(x,yc)$ for all $c\in E_0$. This does not require scalar linearity in each argument.

## Proof sketch

On the free algebra, adding in the first variable tests the map $\Delta^+-(f\mapsto f\otimes1+1\otimes f)$ on the first tensor factor. The weight modules of $P$ are finite free, so tensoring with $P$ preserves this kernel. Repeat in the second variable, using flatness of $\Gamma$, to identify the common-right tensor of $\Gamma$ with the separately additive elements. Substituting $xc$ for the first variable evaluates $\eta(c)f$ instead of $f$, whereas multiplying the output by $c$ evaluates $f\eta(c)$. Therefore the interlinear condition compares the two left actions on the common-right tensor. Borger–Wieland use the opposite composition convention, so this equalizer is their equalizer of right actions. The weightwise splittings give injectivity of the two- and three-factor inclusions.

## Depends on

- [Additive operations as primitives](additive-operation-kernel.md)
- [Finite freeness of additive operation weights](additive-operation-weight-finite-free.md)
- [Two balanced tensor products of bimodules](../../../../../../Algebra/associative-algebras/hopf-and-monoid-algebras/twisted-bialgebras/right-balanced-bimodule-tensor.md)
- [The monoidal coherence of algebraic approximation](../algebraic-approximation/approximation-monoidal-coherence.md)

## Proof depends on

- [Natural degree-zero operations on T-algebras](degree-zero-natural-operation.md)

## Sources

- C. Rezk, The congruence criterion for power operations in Morava E-theory, Homology, Homotopy and Applications 11(2) (2009), 327–379. — [source edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), proof of Proposition 6.2, pp. 355–356 (arXiv v2, Proposition 6.4).
- J. Borger and B. Wieland, [*Plethystic algebra*](https://maths-people.anu.edu.au/~borger/papers/_all/PlethysticAlgebra.pdf), Advances in Mathematics 194(2) (2005), 246–283, Propositions 10.2–10.3 (pp. 275–277).
