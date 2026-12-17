# Intersecting two monoid translates yields finitely many translates of their common monoid

Let $n$ be a nonnegative integer. For $i\in\{1,2\}$, let $b_i\in\mathbb{Z}^n$, let $P_i\subseteq\mathbb{Z}^n$ be finite, and set $M_i=\{\sum_{p\in P_i}\lambda_p p\mid \lambda_p\in\mathbb{N}\text{ for every }p\in P_i\}$, where $\mathbb{N}=\{0,1,2,\ldots\}$ and an empty sum is the zero vector. For a vector $b$ and a set of vectors $M$, write $b+M=\{b+m\mid m\in M\}$. There is a finite set $B\subseteq\mathbb{Z}^n$, possibly empty, such that

$$(b_1+M_1)\cap(b_2+M_2)=\bigcup_{b\in B}\bigl(b+(M_1\cap M_2)\bigr).$$

## Depends on

None.

## Proof depends on

- [Dickson's lemma for finite products of well-quasi-orders](dickson-s-lemma.md)

## Sources

- J. Leroux, "The general vector addition system reachability problem by Presburger inductive invariants", Logical Methods in Computer Science 6(3:22), 2010, arXiv:1009.1076, Section 7.2, Lemma 7.8, p. 17.
