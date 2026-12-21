# Leading coefficient terms from dominant poles

Let $0<r<R$. Suppose $F$ is meromorphic on a neighbourhood of $|z|\le R$, holomorphic away from its genuine poles, and holomorphic at $0$. Suppose its pole set in the closed disc is nonempty and all those poles lie on $|z|=r$. Let $m$ be the largest of their orders and $A_m$ the set of poles of order $m$. For $\alpha\in A_m$ put

$$C_\alpha=\frac{\lim_{z\to\alpha}(1-z/\alpha)^mF(z)}{(m-1)!}.$$

As $n\to\infty$, the leading terms at that exponential scale satisfy the additive estimate

$$[z^n]F(z)=n^{m-1}\sum_{\alpha\in A_m}C_\alpha\alpha^{-n}+O\!\left(r^{-n}n^{m-2}\right).$$

## Depends on

- [Meromorphic functions in normal form](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-normal-form.md)
- [Order of a meromorphic function at a point](../../../../../Analysis/complex-analysis/cauchy-theory/isolated-singularities-laurent-series-and-residues/isolated-singularities/meromorphic-order-at.md)

## Proof depends on

- [Residue polynomial for a pole under coefficient extraction](pole-residue-polynomial.md)
- [Meromorphic coefficient expansion on a disc](meromorphic-disc-coefficients.md)

## Proof outline

$F$ has no pole on $|z|=R$, so the meromorphic coefficient expansion on the disc of radius $R$ gives $[z^n]F(z)=\sum_\alpha\alpha^{-n}P_\alpha(n)+E_n$, summed over the poles, with $\alpha^{-n}P_\alpha(n)=-\operatorname{Res}_{z=\alpha}\bigl(F(z)z^{-n-1}\bigr)$, $P_\alpha$ of degree one less than the order of $\alpha$, and $|E_n|\le R^{-n}\max_{|z|=R}|F(z)|$. Near $\alpha\in A_m$ write $F(z)=(z-\alpha)^{-m}H(z)$ with $H$ holomorphic at $\alpha$ and $H(\alpha)\ne0$. By the residue polynomial, the leading coefficient of $P_\alpha$ is $-(-1)^{m-1}H(\alpha)/(\alpha^m(m-1)!)$, which is $C_\alpha$ because $(1-z/\alpha)^mF(z)=(-\alpha)^{-m}H(z)$. Every pole has modulus $r$, so the lower terms of these $P_\alpha$ and the polynomials of the poles of order less than $m$ contribute $O(r^{-n}n^{m-2})$, and $E_n=O(R^{-n})$ is smaller because $r<R$.

## Expansion

- A good expansion links a settled source that states this estimate for several poles of the same modulus and maximal order, with $C_\alpha$ as defined above, or narrows the statement to what such a source states.

## Remarks

The source's claims beyond the statement above. "If $f(z)$ has multiple poles of minimal modulus, and several of them have maximum order, then we must consider cancellation between their asymptotic contributions." (Pemantle, Wilson and Melczer, §3.2, p. 82). "When several dominant singularities of $f(z)$ have the same modulus and are regularly spaced on the boundary of the disc of convergence, they may induce complete cancellations of the main exponential terms in the asymptotic expansion of the coefficient $f_n$." (Flajolet and Sedgewick, §IV.6.1, p. 264).

## Sources

- Robin Pemantle, Mark C. Wilson and Stephen Melczer, *Analytic Combinatorics in Several Variables*, expanded 2nd ed., Cambridge University Press, 2024, [§3.2, Lemma 3.6, Proposition 3.7 and its proof, pp. 80–82, and the discussion of poles of equal modulus and order, p. 82](https://acsvproject.com/PemantleWilsonMelczer23.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IV.6.1, discussion of contributions of equal modulus and cancellation, pp. 263–264](https://ac.cs.princeton.edu/home/AC.pdf).
