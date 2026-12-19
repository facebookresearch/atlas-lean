# Finite-dimensional abelian lifts

**Theorem (Patchell and Shiner, Theorem C, specialization used in the proof of Theorem A).** Let $M$ be a $\mathrm{II}_1$ factor, $\mathcal U$ a nonprincipal ultrafilter on $\mathbb N$, and $k$ a positive integer. Suppose $A,B\subseteq M^{\mathcal U}$ are separable abelian von Neumann subalgebras that are $2k$-independent for the ultrapower trace. There are sequences $(C_n)_{n\in\mathbb N}$ and $(D_n)_{n\in\mathbb N}$ of finite-dimensional abelian von Neumann subalgebras of $M$ such that $C_n$ and $D_n$ are $k$-independent for the trace on $M$ for every $n$, and

$$
A\subseteq\prod_{\mathcal U}C_n,\qquad B\subseteq\prod_{\mathcal U}D_n.
$$

For a positive integer $m$, subalgebras $P,Q$ of a tracial von Neumann algebra with trace $\tau$ are $m$-independent in the sense of Definition 2.1 (§2, p. 2) if $\tau(a_1b_1\cdots a_rb_r)=0$ whenever $1\le r\le m$ and all the $a_i$ and $b_i$ are trace-zero elements of $P$ and $Q$, respectively. The condition also allows $b_r=1$ and, when $r\ge 2$, $a_1=1$. To compare with the [topic conventions](../independence-and-lifting-conventions.md), the order $m$ here counts pairs: expressed as a cutoff on total word length, the bound is $2m$ centered letters, not $m$.

The products on the right are tracial ultraproducts with the inherited traces, viewed inside $M^{\mathcal U}$ via the coordinate inclusions. In the proof of Theorem C (§2, p. 8), the even alternating moment criterion is the step that turns the vanishing moments of the chosen bases into independence of the coordinate algebras.

## Depends on

- [Tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md)
- [Finite-order independence and lifting unitaries](../independence-and-lifting-conventions.md)

## Proof depends on

- [Even alternating moment criterion](even-alternating-moment-criterion.md)

## Sources

- G. Patchell and A. Shiner, [Lifting for $N$-independent sets in $\mathrm{II}_1$ factors](https://arxiv.org/abs/2609.10087v1), Theorem C (§1, p. 2), Definition 2.1 (§2, p. 2), the proof of Theorem C (§2, p. 8), and its application in the proof of Theorem A (§2, pp. 8–9).
