# Rings of M-polynomials

The $M$-polynomials in a family of unknowns are polynomials in all their shifts. They form the free $M$-algebra on those unknowns.

Let $M$ be a monoid and $A$ a [commutative ring with identity](../../rings-and-fields/commutative-ring-with-identity.md) on which $M$ acts by [ring endomorphisms](monoid-actions-on-rings.md), written $m \mapsto \sigma^m$. For a set $I$ of indices, form the ordinary polynomial ring

$$
P = A[\sigma^u(X_i) \mid u \in M,\ i \in I],
$$

with one indeterminate for each pair $(u,i)$. Write $X_i = \sigma^1(X_i)$. The action of $M$ on $P$ [extends the action on coefficients](smul-c.md) and [acts on indeterminates](smul-x.md) by $\sigma^m(\sigma^u(X_i)) = \sigma^{mu}(X_i)$.

For any commutative ring $B$ with identity on which $M$ acts by ring endomorphisms, fix an [equivariant ring homomorphism](equivariant-ring-homomorphisms.md) $h : A \to B$. Assignments $(b_i)_{i \in I} \in B^I$ correspond bijectively to equivariant ring homomorphisms $F : P \to B$ extending $h$. The assignment determines $F$ by $F(\sigma^u(X_i)) = \sigma^u(b_i)$, and the inverse reads off $b_i = F(X_i)$.

Taking $I = \{1,\dots,n\}$ gives the ring of $M$-polynomials in $n$ unknowns. The universal property for an arbitrary index set $I$ is derived here. For $I = \varnothing$ the empty assignment gives the unique extension of $h$.

## Remarks

The source's claims beyond the statement above. For a difference ring $A$, Pogudin, Scanlon and Wibmer (arXiv:1909.03239v2, Section 2.1, Definition 2.3, Difference polynomials) build the free difference $A$-algebra on one generator $X$ (their ring of difference polynomials in $X$ over $A$) concretely: it is the usual polynomial ring $A[\sigma^j(X) \mid j \in \mathbb{N}]$ with one variable for each $\sigma^j(X)$, $j \in \mathbb{N}$, and $\sigma$ sends $\sigma^j(X)$ to $\sigma(\sigma^j(X)) := \sigma^{j+1}(X)$. The $n$-variable version, for $\boldsymbol{X} = (X_1, \dots, X_n)$, is $A[\sigma^j(\boldsymbol{X}) \mid j \in \mathbb{N}]$.

Their Example 2.5 (Fibonacci numbers; ibid., Section 2.1) reads the recurrence $f_{n+2} = f_{n+1} + f_n$ of $f := (1, 1, 2, 3, 5, \dots) \in \mathbb{C}^{\mathbb{N}}$ as the statement that $f$ is a zero of $\sigma^2(X) - \sigma(X) - X = 0$, an equation given by the element $\sigma^2(X) - \sigma(X) - X \in \mathbb{C}[\sigma^j(X) \mid j \in \mathbb{N}]$.

After Definition 2.6 (ibid., Section 2.2) they observe that any difference ring is in particular an $\mathbb{N}$-ring, for the monoid $(\mathbb{N}, +)$.

## Sources

- Gleb Pogudin, Thomas Scanlon and Michael Wibmer, *Solving difference equations in sequences: universality and undecidability*, Forum of Mathematics, Sigma 8 (2020), e33, https://doi.org/10.1017/fms.2020.14; arXiv:1909.03239v2, Section 2, Definitions 2.10 and 2.11 (the ring and its universal property for finitely many unknowns), Definition 2.3 and Example 2.5 (not read; unverified).
