# Nested evaluation of noncrossing partitions

Let $B$ be a unital complex algebra and $A$ a complex $B$-bimodule. For $n\ge 1$, let
$f_n:A^{\otimes_B n}\to B$ be linear $B$-bimodule maps, where the tensor products
are algebraically balanced over the possibly noncommutative algebra $B$.
For $\pi\in NC(n)$, choose an interval block $V=\{k,\ldots,\ell\}$ and put
$b=f_{\ell-k+1}(a_k,\ldots,a_\ell)$. Remove $V$, insert $b$ by the right action
on $a_{k-1}$ when $k>1$, or by the left action on $a_{\ell+1}$ when $k=1$ and
another block remains, and evaluate the resulting partition recursively.
For the one-block partition use $f_n$. For $n=0$, set
$A^{\otimes_B0}=B$ and $f_\emptyset=\operatorname{id}_B$.

## Construction

The balancing identities are

$$
f_n(\ldots,a_i b,a_{i+1},\ldots)
=f_n(\ldots,a_i,b a_{i+1},\ldots),
$$

and the outer bimodule identity is

$$
f_n(b a_1,\ldots,a_n c)=b\,f_n(a_1,\ldots,a_n)\,c.
$$

They preserve the order of noncommuting coefficients in the recursive insertions.

## Depends on

- [Rings](../../../../../Algebra/rings-and-fields/ring.md)
- [Modules](../../../../../Algebra/modules/module.md)
- [Noncrossing partitions](../../../../../Combinatorics/set-partitions/noncrossing-partitions/noncrossing-partitions-and-the-refinement-order/noncrossing-partition.md)

## Expansion

Give the generic $B$-bimodule and algebraically balanced tensor
constructors, the interval-block lemma for a finite noncrossing partition, and
the recursive evaluation construction. Prove its independence of interval-removal
order and its balancing and outer bimodule identities. Retain the zero-arity
identity map on $B$. A tensor product over a commutative base or a C*-expectation
specialization does not replace the general bimodule construction.

## Sources

- Roland Speicher, Combinatorial theory of the free product with amalgamation and operator-valued free probability theory, Memoirs of the American Mathematical Society 132, no.627, 1998 — [checked edition](https://rolandspeicher.com/wp-content/uploads/2020/05/memoirs.pdf), §2.1 Definition 2.1.1, Remarks 2.1.3 and balancing argument, printed pp.11–13.
