# Factorial valuation deficits sum to the prime-power thresholds

Let $p$ be prime and $m\geq 1$ an integer. For each integer $a\geq 0$, let $e_p(a)=v_p(a!)$ be the exponent of $p$ in $a!$, with $0!=1$. For each integer $k\geq 1$, let $s(p^k)$ be the least positive integer $a$ with $e_p(a)\geq k$. Then

$$
p\sum_{\substack{j\geq 0\,\text{integer}\\ pj<s(p^m)}}\bigl(m-e_p(pj)\bigr)=\sum_{k=1}^{m}s(p^k).
$$

The sum on the left includes $j=0$, whose contribution after multiplication by $p$ is $pm$.

## Depends on

- [Least degree of a monic null polynomial](factorial-threshold.md)

## Proof depends on

- [Factorial degrees for a prime-power modulus](prime-power-factorial-degrees.md)

## Proof sketch

Write $S_m=s(p^m)$ and let $A_m$ be the left-hand side. When $m=1$, $S_1=p$, so only $j=0$ contributes and $A_1=p$. For the induction step, both $S_m$ and $S_{m+1}$ are multiples of $p$. The threshold cannot decrease, and $e_p(S_m+p)\geq e_p(S_m)+1$, so $S_{m+1}$ is either $S_m$ or $S_m+p$.

In both cases the old terms contribute an increase of $S_m$: each of the $S_m/p$ terms increases by one before multiplication by $p$. If the threshold stays fixed, this is the entire increase. If it advances by $p$, then $e_p(S_m)=m$ since $S_m$ has reached level $m$ but not level $m+1$. The additional term at $j=S_m/p$ contributes $p((m+1)-e_p(S_m))=p$. Thus in both cases $A_{m+1}-A_m=S_{m+1}$, which proves the identity by induction.

## Sources

- E. Specker, N. Hungerbühler, and M. Wasem, [*The Ring of Polyfunctions over ℤ/nℤ*](https://arxiv.org/html/2106.11788v2), *Communications in Algebra* 51 (2023), 116–134; arXiv:2106.11788v2, §2.3.1, definition of $e_p$ preceding the proof of Proposition 11 and equation (8) with its induction argument, p. 12.
