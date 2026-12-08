# Finite presentation tests for tensor domination

Let $f:P\to M$ and $g:P\to Q$ be linear maps of ordinary modules over a
commutative unital ring $R$, with the same domain. Then $g$ dominates $f$ if
and only if $\ker(f\otimes_R\mathrm{id}_N)\subseteq
\ker(g\otimes_R\mathrm{id}_N)$ for every finitely presented ordinary
$R$-module $N$. There is no finiteness or flatness requirement on $P,M,Q$.

## Proof

For an arbitrary test module $N$, write $N=\operatorname{colim}N_i$ with
finitely presented stages. The bilinear swap $x\otimes y\mapsto y\otimes x$
and the tensor–colimit comparison
identify the maps $f\otimes 1_N$ and $g\otimes 1_N$ with the directed colimits
of their stage maps. For each stage map $a_i$, apply directed exactness to
$0\to\ker(a_i)\to\operatorname{dom}(a_i)\to\operatorname{im}(a_i)\to0$.
The colimit of the image inclusions is injective, by directed exactness
applied to their cokernel sequences. Thus the kernel of the colimit map is
the colimit of the stage kernels, with its induced inclusion into the source.
The hypothesized stagewise inclusion for $f$ and $g$ therefore gives the
inclusion for $N$. The other implication just restricts the tests.

## Sources

- [Stacks Project, Algebra, finite-presentation test for domination](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L20762-L20780)
- [Stacks Project, Algebra, tensor symmetry](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L1779-L1803)

## Depends on

- [Universal tensor kernel domination](universal-tensor-kernel-domination.md)
- [Finite free presentations over a ring](../../coherence-and-products/tensor-tests/kernel-presentation-and-finite-free-ladder.md)

## Proof depends on

- [Every module as a directed limit of finite presentations](../directed-models/every-module-as-a-directed-limit-of-finite-presentations.md)
- [Tensoring a directed module colimit](../directed-models/tensoring-a-directed-module-colimit.md)
- [Exact directed colimits of module sequences](../directed-models/exact-directed-colimits-of-module-sequences.md)
