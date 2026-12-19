# The kernel of a perfect-closure map

Let $i:K\to L$ be a unital homomorphism of commutative semirings, where $L$ has exponential characteristic $p$ and its $p$th power map is bijective. Let $N_p(K)$ be the nilradical of $K$ if $p>1$, and the zero ideal otherwise. Assume that for each $x\in L$ some $x^{p^n}$, $n\ge0$, is in the image of $i$, and that $\ker i\subseteq N_p(K)$. Then $\ker i=N_p(K)$. Here exponential characteristic $p$ means characteristic zero with $p=1$, or prime characteristic $p$.

## Idea

If $x\in N_p(K)$, then $x^{p^n}=0$ for some $n$, so $i(x)^{p^n}=0$. Iterating the injective $p$-th power map in $L$ cannot send a nonzero element to zero. Thus $i(x)=0$: the whole ideal [lies in the kernel](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsPerfectClosure.lean#L194 "RingHom.pNilradical_le_ker_of_perfectRing"). The reverse inclusion is a hypothesis.

## Statements

- [The kernel detected by powers in the source](the-kernel-detected-by-powers-in-the-source.md) — `IsPerfectClosure.ker_eq`.
