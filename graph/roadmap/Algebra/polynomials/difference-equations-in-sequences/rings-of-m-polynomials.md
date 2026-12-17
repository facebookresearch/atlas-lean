# Rings of M-polynomials

The $M$-polynomials over a ring with an action of a monoid $M$ are the polynomials in all shifts of finitely many unknowns; they form the free $M$-algebra on those unknowns.

Let $M$ be a monoid and $A$ a commutative ring with an action of $M$ by [ring endomorphisms](monoid-actions-on-rings.md), written $m \mapsto \sigma^m$. For unknowns $\boldsymbol{X} = (X_1, \dots, X_n)$, the ring of *$M$-polynomials* $A[\sigma^m(\boldsymbol{X}) \mid m \in M]$ is the ordinary polynomial ring over $A$ in the indeterminates $\sigma^m(X_i)$, $m \in M$, $1 \le i \le n$, with the action of $M$ that extends the action on $A$ and satisfies $\sigma^{m_1}(\sigma^{m_2}(X_i)) = \sigma^{m_1 m_2}(X_i)$. It is the free $M$-algebra over $A$ on $X_1, \dots, X_n$.

## Depends on

- [Monoid action on a semiring by semiring endomorphisms](monoid-actions-on-rings.md)
- [Commutative ring with identity](../../rings-and-fields/commutative-ring-with-identity.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. For a difference ring $A$, Pogudin, Scanlon and Wibmer (arXiv:1909.03239v2, Section 2.1, Definition 2.3, Difference polynomials) build the free difference $A$-algebra on one generator $X$ (their ring of difference polynomials in $X$ over $A$) concretely: it is the usual polynomial ring $A[\sigma^j(X) \mid j \in \mathbb{N}]$ with one variable for each $\sigma^j(X)$, $j \in \mathbb{N}$, and $\sigma$ sends $\sigma^j(X)$ to $\sigma(\sigma^j(X)) := \sigma^{j+1}(X)$. The $n$-variable version, for $\boldsymbol{X} = (X_1, \dots, X_n)$, is $A[\sigma^j(\boldsymbol{X}) \mid j \in \mathbb{N}]$.

Their Example 2.5 (Fibonacci numbers; ibid., Section 2.1) reads the recurrence $f_{n+2} = f_{n+1} + f_n$ of $f := (1, 1, 2, 3, 5, \dots) \in \mathbb{C}^{\mathbb{N}}$ as the statement that $f$ is a zero of $\sigma^2(X) - \sigma(X) - X = 0$, an equation given by the element $\sigma^2(X) - \sigma(X) - X \in \mathbb{C}[\sigma^j(X) \mid j \in \mathbb{N}]$.

After Definition 2.6 (ibid., Section 2.2) they observe that any difference ring is in particular an $\mathbb{N}$-ring, for the monoid $(\mathbb{N}, +)$.

## Sources

- Gleb Pogudin, Thomas Scanlon and Michael Wibmer, *Solving difference equations in sequences: universality and undecidability*, Forum of Mathematics, Sigma 8 (2020), e33, https://doi.org/10.1017/fms.2020.14; read in arXiv:1909.03239v2, Definitions 2.3 and 2.10 and Example 2.5 of Section 2.
