# Factorization from domination and a finitely presented cokernel

Let $f:P\to M$ and $g:P\to Q$ be linear maps over a commutative unital
ring $R$, and suppose $\operatorname{coker} f$ is finitely presented.
Then $g$ dominates $f$ if and only if $g=h f$ for some $R$-linear map
$h:M\to Q$. In particular, no projectivity or finite-generation hypothesis
on $P$ is needed.

## Proof sketch

In the pushout $T$, quotienting by the image of $j_Q$ gives
$\operatorname{coker}j_Q\cong\operatorname{coker}f$: the map is induced by
$(q,m)\mapsto m\bmod\operatorname{im}f$, and its inverse by $j_M$.
Domination makes $j_Q$ pure. The resulting pure short exact sequence with
finitely presented quotient splits, so $j_Q$ has a retraction $r:T\to Q$.
Then $h=rj_M$ satisfies $hf=rj_Qg=g$. Conversely tensoring a factorization
shows the kernel inclusion for every test module.

## Sources

- [The Stacks Project, Algebra, domination for maps with finitely presented cokernel](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L20819-L20843)

## Depends on

- [Universal tensor kernel domination](universal-tensor-kernel-domination.md)
- [Kernel presentation agrees with finite free presentation over a ring](../../coherence-and-products/tensor-tests/kernel-presentation-and-finite-free-ladder.md)

## Proof depends on

- [Ordinary module pushout quotient](ordinary-module-pushout-quotient.md)
- [Domination and the pure pushout map](domination-and-the-pure-pushout-map.md)
- [Splitting a pure sequence with finitely presented quotient](splitting-a-pure-sequence-with-finite-presentation-quotient.md)
