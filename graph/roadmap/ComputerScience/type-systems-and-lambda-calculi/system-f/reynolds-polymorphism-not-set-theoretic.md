# Reynolds's theorem: Polymorphism is Not Set-Theoretic

Impredicative second-order polymorphism (System F) admits no non-trivial naive set-theoretic model in classical set theory: any set-theoretic interpretation interpreting function types as full set-theoretic function spaces collapses every type to at most a singleton.

**Theorem (Reynolds, 1984; Reynolds and Plotkin, 1993).** Suppose a set-theoretic model of Church-style System F (with type variables, arrow types $\sigma \to \tau$, universal types $\forall \alpha.\,\tau$, term abstraction/application, and type abstraction $\Lambda \alpha.\, t$ / type application $t\,[\sigma]$) consists of a set (universe) $\mathcal{U}$ of sets and semantic interpretations $⟦\tau⟧_\rho \in \mathcal{U}$ (for every type environment $\rho$ mapping type variables into $\mathcal{U}$) satisfying:

1. (**Full function spaces**) For all $A, B \in \mathcal{U}$, the full set-theoretic function space $B^A$ belongs to $\mathcal{U}$, and $⟦\sigma \to \tau⟧_\rho = (⟦\tau⟧_\rho)^{⟦\sigma⟧_\rho}$, with $\lambda$-abstraction and application interpreted as set-theoretic function formation and evaluation.
2. (**Impredicative universal types in the universe**) For every type $\tau$ and environment $\rho$, $⟦\forall \alpha.\,\tau⟧_\rho$ is a subset of the dependent product $\prod_{S \in \mathcal{U}} ⟦\tau⟧_{\rho[\alpha \mapsto S]}$ that itself belongs to $\mathcal{U}$ (universe closure under $\forall$), supporting type abstraction and type application satisfying the $\beta$-law $⟦(\Lambda \alpha.\, t)[\sigma]⟧_\rho = ⟦t⟧_{\rho[\alpha \mapsto ⟦\sigma⟧_\rho]}$.

Then every set $S \in \mathcal{U}$ (and hence every semantic type $⟦\tau⟧_\rho$) has cardinality at most $1$; in particular, there is no classical set-theoretic model of System F in which any type has at least two distinct elements.

## Depends on

- [Extrinsic typing of pure System F terms](the-five-typing-rules-of-pure-system-f/typing.md)

## Proof depends on

None.

## Expansion

Formalize set-theoretic models $(\mathcal{U}, ⟦\cdot⟧)$ of Church-style System F ([System F typing](the-five-typing-rules-of-pure-system-f/typing.md)) with full function spaces and universe-closed impredicative $\forall$-types. Follow Reynolds (1984) and the simplified functorial proof of Reynolds and Plotkin (1993): assume some set $B \in \mathcal{U}$ has $|B| \ge 2$, define the covariant set functor $T(X) = B^{(B^X)}$ (encoded as the System F type operator $T(\alpha) = (\alpha \to \beta) \to \beta$ where $\beta$ denotes $B$), and define the impredicative initial-algebra type $A = \forall \alpha.\, (T(\alpha) \to \alpha) \to \alpha \in \mathcal{U}$. Using the fact that $⟦A⟧ \in \mathcal{U}$ and $⟦T(A)⟧ \in \mathcal{U}$ allow instantiating $\forall \alpha$ at $T(A)$, restrict $⟦A⟧$ via Reynolds's parametricity-style subset construction to extract an actual initial $T$-algebra $X$ (Reynolds and Plotkin, 1993, Section 3), so that Lambek's lemma yields an isomorphism $T(X) \cong X$, contradicting Cantor's theorem $|B^{B^X}| > |X|$ for every set $X$ when $|B| \ge 2$.

## Sources

- J. C. Reynolds, "Polymorphism is not set-theoretic", in *Semantics of Data Types* (G. Kahn, D. B. MacQueen, and G. Plotkin, eds.), LNCS 173, Springer, 1984, 145–156.
- J. C. Reynolds and G. D. Plotkin, "On functors expressible in the polymorphic typed lambda calculus", *Information and Computation* 105(1) (1993), 1–29, Sections 2–4.
