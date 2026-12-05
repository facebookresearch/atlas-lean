# ML domination at one finite presentation stage

Let $R$ be a commutative unital ring, and write $M$ as the colimit of any
small nonempty directed system of finitely presented ordinary $R$-modules
$(M_i,u_{ij})$, with maps $f_i:M_i\to M$. Then $M$ is Mittag–Leffler if
and only if, for each $i$, there is a single $j\ge i$ such that
$u_{ij}:M_i\to M_j$ dominates $f_i$. Since $f_i=f_j u_{ij}$, the two tensor
kernels at that stage are equal for every test module. Neither the system
nor the test modules are assumed countable, and no flatness is assumed.

## Proof sketch

If $M$ is Mittag–Leffler, apply its definition to $f_i$ to get a witness
$g:M_i\to Q$. The image of $g$ is finitely generated since $M_i$ has a
finite free presentation, so $\operatorname{coker}g=Q/\operatorname{im}g$
is finitely presented. Since $f_i$ dominates $g$, it factors as $f_i=hg$
through $Q$. Lift $h:Q\to M$ through a stage; after taking an upper bound
this is $h':Q\to M_k$ with $k\ge i$. The stage maps $h'g$ and $u_{ik}$
are equal in the colimit. Use the common-stage equality for maps from the
finitely presented $M_i$ to find $j\ge k$ where they agree. Thus
$u_{ij}=(u_{kj}h')g$ and it dominates $f_i$ uniformly in the test module.

Conversely, for $f:P\to M$ with $P$ finitely presented write $f=f_i b$ using
a stage factorization, and choose $j$ as in the stage criterion. Precomposing
both maps by $b\otimes 1_N$ pulls back their equal kernels for every $N$,
so $g=u_{ij}b$ is the required intrinsic witness.

## Sources

- [The Stacks Project, Algebra, equivalence of the intrinsic and stage conditions](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L20846-L20904)
- [Angeleri Hügel and Herbera, Mittag-Leffler conditions on modules, Theorem 5.1(2)–(3)](https://arxiv.org/pdf/0704.3690v1#page=21)

## Depends on

- [Mittag–Leffler ordinary modules](mittag-leffler-ordinary-modules.md)
- [Directed systems of ordinary modules](../directed-models/directed-systems-of-ordinary-modules.md)
- [Direct sum quotient model for module colimits](../directed-models/direct-sum-quotient-model-for-module-colimits.md)
- [Kernel presentation agrees with finite free presentation over a ring](../../coherence-and-products/tensor-tests/kernel-presentation-and-finite-free-ladder.md)

## Proof depends on

- [Factorization from domination and a finitely presented cokernel](../purity-and-domination/factorization-from-domination-and-an-fp-cokernel.md)
- [Finitely presented maps through a directed stage](../directed-models/finitely-presented-maps-through-a-directed-stage.md)
- [Quotients by finitely generated kernels preserve finite presentation](../../coherence-and-products/coherent-modules/finitely-presented-quotient-finite-kernel.md)
- [A finite presentation gives a finite free right-exact ladder](../../finite-presentations-and-tensor-products/finite-presentation-right-exact-free-ladder.md)
