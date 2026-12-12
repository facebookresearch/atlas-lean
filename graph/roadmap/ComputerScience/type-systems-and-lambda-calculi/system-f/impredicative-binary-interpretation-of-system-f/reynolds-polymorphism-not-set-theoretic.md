# Reynolds's theorem: second-order polymorphism admits no non-trivial set-theoretic model

Impredicative parametric polymorphism (System $F$) cannot be interpreted in the category $\mathbf{Set}$ with function types as full set-theoretic function spaces unless every type collapses to at most one element.

**Theorem (Reynolds, 1984).** Let $\mathcal{M}$ be any set-theoretic model of System $F$ (the polymorphic second-order $\lambda$-calculus) in which:

1. each closed type $\tau$ denotes a set $⟦ \tau ⟧$;
2. each function type $\sigma \to \tau$ denotes the full set-theoretic function space $⟦ \tau ⟧^{⟦ \sigma ⟧}$;
3. each polymorphic type $\forall \alpha.\, \tau(\alpha)$ denotes a subset of the product $\prod_{S} ⟦ \tau(S) ⟧$ indexed over all semantic types $S$ in the universe, supporting type abstraction and type application with $\beta$-equality.

Then $\mathcal{M}$ is trivial: every type in the model has cardinality at most $1$ (that is, $|⟦ \tau ⟧| \le 1$ for every type $\tau$).

## Depends on

- [Curry-style System F](../curry-style-system-f/curry-style-system-f.md)
- [Definable connectives and data types in System F](../curry-style-system-f/definable-connectives-and-data-types-in-system-f.md)

## Proof depends on

- [Curry-style System F](../curry-style-system-f/curry-style-system-f.md)
- [Definable connectives and data types in System F](../curry-style-system-f/definable-connectives-and-data-types-in-system-f.md)

## Expansion

Formalize set-theoretic environments and models of System $F$ where arrow types are interpreted as full function sets $B^A$ and $\forall \alpha.\, T(\alpha)$ carries polymorphic instantiation maps satisfying $\beta$-reduction. Follow Reynolds's cardinality / Cantor diagonalization proof (with Pitts's simplification): assume some type $B$ has cardinality $|B| \ge 2$, define the covariant double-exponential functor $T(X) = (X \to B) \to B$ (so $|T(X)| = |B|^{|B|^{|X|}} > |X|$ by Cantor's theorem), construct the System $F$ weak initial $T$-algebra $A = \forall \alpha.\, (T(\alpha) \to \alpha) \to \alpha$ with a definable retraction/surjection or injection $T(A) \hookrightarrow A$ via Lambek's lemma / Reynolds's pairing on $T(X) = (X \to 2) \to 2$, obtaining the cardinality contradiction $|T(A)| \le |A| < |T(A)|$.

## Sources

- J. C. Reynolds, "Polymorphism is not set-theoretic", in *Semantics of Data Types* (G. Kahn, D. B. MacQueen, and G. Plotkin, eds.), LNCS 173, Springer, 1984, 145–156.
- J. C. Reynolds and G. D. Plotkin, "On functors expressible in the polymorphic typed lambda calculus", *Information and Computation* 105(1) (1993), 1–29.
