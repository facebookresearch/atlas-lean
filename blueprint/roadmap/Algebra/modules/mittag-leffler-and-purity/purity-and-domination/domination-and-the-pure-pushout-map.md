# Domination and the pure pushout map

Let $f:P\to M$ and $g:P\to Q$ be linear maps of ordinary modules over a
commutative unital ring $R$, and let $T$ be their pushout. The pushout
map $j_Q:Q\to T$ is universally injective if and only if $g$ dominates $f$.
Equivalently, the required direction of inclusion is
$\ker(f\otimes_R 1_N)\subseteq\ker(g\otimes_R 1_N)$ for every module $N$.

## Proof sketch

From the quotient model, $j_Q(q)=0$ iff $(q,0)=(gx,-fx)$ for some $x\in P$.
Thus $\ker j_Q=g(\ker f)$. The tensor pushout comparison lets us apply
exactly the same identity to the tensored maps for each test $N$.
The vanishing of that image is the displayed kernel inclusion.

## Sources

- [The Stacks Project, Algebra, domination and the universally injective pushout leg](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L20782-L20813)

## Depends on

- [Universal tensor kernel domination](universal-tensor-kernel-domination.md)
- [Universally injective ordinary module maps](universally-injective-ordinary-module-maps.md)
- [Ordinary module pushout quotient](ordinary-module-pushout-quotient.md)

## Proof depends on

- [Tensor comparison for the module pushout](tensor-comparison-for-the-module-pushout.md)
