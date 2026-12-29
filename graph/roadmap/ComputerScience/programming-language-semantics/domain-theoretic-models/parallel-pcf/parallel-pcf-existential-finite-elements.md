# Finite elements are definable in PCF with the parallel conditional and the existential

Let $D_\sigma$ be the domain of any type $\sigma$ in Plotkin's standard interpretation of
$\mathcal{L}_{PA+\exists}$, the extension of $\mathcal{L}_{PA}$ by the continuous existential.
The ground domains of truth values and natural numbers are flat, and function types use
functions preserving directed suprema, ordered pointwise.

An element $d$ of $D_\sigma$ is *finite* if for every directed subset $X$ of $D_\sigma$
with $d \sqsubseteq \bigsqcup X$, some $x \in X$ satisfies $d \sqsubseteq x$. Here
$\sqsubseteq$ denotes the domain order, $\bigsqcup X$ the least upper bound of $X$, and
$X$ is directed when it is nonempty and each pair in it has an upper bound in it.

For every finite $d \in D_\sigma$ there is a closed term of type $\sigma$ in
$\mathcal{L}_{PA+\exists}$ whose denotation is $d$. The term can be chosen without any
occurrence of $\exists$.

## Depends on

- [PCF with the parallel conditional](../pcf-with-the-parallel-conditional.md)
- [Plotkin's definability theorem](../plotkin-s-definability-theorem.md)

## Proof depends on

- [Finite elements are definable in PCF with the parallel conditional](../finite-elements-are-definable-with-parallel.md)

## Sources

- G. D. Plotkin, "LCF considered as a programming language", *Theoretical Computer Science* 5(3):223–255, 1977, <https://homepages.inf.ed.ac.uk/gdp/publications/LCF.pdf>: Section 4, the definition of finite elements on page 237, Lemma 4.5 on pages 239–240 and the use of its witnesses in the proof of Theorem 4.3 on page 240; Section 5, the extension of the interpretation by a clause for $\exists$ on page 251 and the reuse of the proof of Theorem 4.3 on page 254.
