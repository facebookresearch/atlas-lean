# Rings of M-polynomials

The $M$-polynomials over a ring with an action of a monoid $M$ are the polynomials in all shifts of finitely many unknowns; they form the free $M$-algebra on those unknowns.

Let $M$ be a monoid and $A$ a commutative ring with an action of $M$ by [ring endomorphisms](monoid-actions-on-rings.md), written $m \mapsto \sigma^m$. For unknowns $\boldsymbol{X} = (X_1, \dots, X_n)$, the ring of *$M$-polynomials* $A[\sigma^m(\boldsymbol{X}) \mid m \in M]$ is the ordinary polynomial ring over $A$ in the indeterminates $\sigma^m(X_i)$, $m \in M$, $1 \le i \le n$, with the action of $M$ that extends the action on $A$ and satisfies $\sigma^{m_1}(\sigma^{m_2}(X_i)) = \sigma^{m_1 m_2}(X_i)$. It is the free $M$-algebra over $A$ on $X_1, \dots, X_n$.

## Remarks

The source's claims beyond the statement above.

> Definition 2.3 (Difference polynomials). Let $A$ be a difference ring.
>
> - The free difference $A$-algebra in one generator $X$ over $A$ also called the ring of difference polynomials in $X$ over $A$, may be realized as the ordinary polynomial ring, $A[\sigma^j(X) \mid j \in \mathbb{N}]$, in the indeterminates $\{\sigma^j(X) \mid j \in \mathbb{N}\}$ with the action $\sigma(\sigma^j(X)) := \sigma^{j+1}(X)$.
> - Similarly, for $\boldsymbol{X} = (X_1, \dots, X_n)$, one obtains the difference polynomial ring $A[\sigma^j(\boldsymbol{X}) \mid j \in \mathbb{N}]$ in $n$ variables.

— Pogudin, Scanlon and Wibmer, arXiv:1909.03239v2, Section 2.1, Definition 2.3.

> Example 2.5 (Fibonacci numbers). Consider the Fibonacci sequence $f := (1, 1, 2, 3, 5, \dots) \in \mathbb{C}^{\mathbb{N}}$. Then the fact that the sequence satisfies a recurrence $f_{n+2} = f_{n+1} + f_n$ can be expressed by saying that $f$ is a solution of a difference equation $\sigma^2(X) - \sigma(X) - X = 0$, where $\sigma^2(X) - \sigma(X) - X \in \mathbb{C}[\sigma^j(X) \mid j \in \mathbb{N}]$.

— Pogudin, Scanlon and Wibmer, arXiv:1909.03239v2, Section 2.1, Example 2.5.

> We note that every difference ring is an $\mathbb{N}$-ring for the monoid $(\mathbb{N}, +)$.

— Pogudin, Scanlon and Wibmer, arXiv:1909.03239v2, Section 2.2, after Definition 2.6.

## Expansion

Solutions of systems of $M$-polynomial equations are defined in [solutions of systems of M-polynomial equations](solutions-of-difference-equations.md).

Statement prerequisites:

- [Monoid action on a semiring by semiring endomorphisms](monoid-actions-on-rings.md)
- [Commutative ring with identity](../../rings-and-fields/commutative-ring-with-identity.md)

## Sources

- Gleb Pogudin, Thomas Scanlon and Michael Wibmer, *Solving difference equations in sequences: universality and undecidability*, Forum of Mathematics, Sigma 8 (2020), e33, https://doi.org/10.1017/fms.2020.14; read in arXiv:1909.03239v2, Definitions 2.3 and 2.10 and Example 2.5 of Section 2.
