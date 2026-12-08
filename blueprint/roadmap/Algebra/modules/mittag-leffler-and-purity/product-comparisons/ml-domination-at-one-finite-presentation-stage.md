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
this is $h':Q\to M_k$ with $k\ge i$ and $h=f_kh'$. Then
$f_kh'g=f_i=f_ku_{ik}$. Since $M_i$ is finitely presented, equality in
$\operatorname{colim}_t\operatorname{Hom}_R(M_i,M_t)$ gives one $j\ge k$
with $u_{kj}h'g=u_{kj}u_{ik}=u_{ij}$. Thus $u_{ij}$ is the postcomposition
of $g$ by $u_{kj}h'$. For every test module $N$, the kernel of
$g\otimes_R 1_N$ is contained in that of $u_{ij}\otimes_R 1_N$;
$g$ dominates $f_i$, so $u_{ij}$ dominates $f_i$ at this same $j$ for all $N$.
The other inclusion follows from $f_i=f_ju_{ij}$.

Conversely, for $f:P\to M$ with $P$ finitely presented write $f=f_i b$ using
a stage factorization, and choose $j$ as in the stage criterion. Precomposing
both maps by $b\otimes 1_N$ pulls back their equal kernels for every $N$,
so $g=u_{ij}b$ is the required intrinsic witness.

## Sources

- [The Stacks Project, Algebra, equivalence of the intrinsic and stage conditions](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L20846-L20904)
- Lidia Angeleri Hügel and Dolors Herbera, [*Mittag-Leffler Conditions on Modules*](https://ddd.uab.cat/pub/artpub/2008/115171/indunimatjou_a2008v57n5p2459.pdf#page=22), *Indiana University Mathematics Journal* 57(5) (2008), 2459–2517. Theorem 5.1(2)–(3), pp. 2483–2484, specialized to all test modules; its proof refers to Proposition 4.4 on p. 2485. The proof of Proposition 4.4, (3)⇒(2), p. 2480, gives the later-stage equality and the postcomposition step (Lemma 4.2(2), p. 2478).

## Depends on

- [Mittag–Leffler ordinary modules](mittag-leffler-ordinary-modules.md)
- [Universal tensor kernel domination](../purity-and-domination/universal-tensor-kernel-domination.md)
- [Directed systems of ordinary modules](../directed-models/directed-systems-of-ordinary-modules.md)
- [Direct sum quotient model for module colimits](../directed-models/direct-sum-quotient-model-for-module-colimits.md)
- [Kernel presentation agrees with finite free presentation over a ring](../../coherence-and-products/tensor-tests/kernel-presentation-and-finite-free-ladder.md)

## Proof depends on

- [Factorization from domination and a finitely presented cokernel](../purity-and-domination/factorization-from-domination-and-an-fp-cokernel.md)
- [Finitely presented maps through a directed stage](../directed-models/finitely-presented-maps-through-a-directed-stage.md)
- [Quotients by finitely generated kernels preserve finite presentation](../../coherence-and-products/coherent-modules/finitely-presented-quotient-finite-kernel.md)
- [A finite presentation gives a finite free right-exact ladder](../../finitely-presented-modules/finite-presentation-right-exact-free-ladder.md)
