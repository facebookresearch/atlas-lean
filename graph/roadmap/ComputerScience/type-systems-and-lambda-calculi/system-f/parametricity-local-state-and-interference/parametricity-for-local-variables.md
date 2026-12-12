# Parametricity for local variables

Restricting functor-category models of local state to *relationally parametric* natural transformations—families of maps that preserve arbitrary binary relations between store shapes—validates representation independence and key contextual equivalences for encapsulated local variables that fail in ordinary functor categories.

In the plain functor category $\mathbf{Cpo}^{\mathcal{W}}$, higher-order procedures can behave non-uniformly across store shapes, causing standard representation-independence laws (such as equating two local counter implementations that increment versus decrement a hidden integer cell) to fail semantically. Requiring every procedure denotation $\phi \in \llbracket \theta_1 \to \theta_2 \rrbracket(W)$ to be *relationally parametric*—mapping $R$-related arguments to $R$-related results for every binary relation $R \subseteq X \times Y$ between store extensions $W \times X$ and $W \times Y$—yields a cartesian closed parametric model in which:

1. two local-state blocks related by a preserved state-representation invariant $R$ have equal denotations;
2. non-local procedures cannot inspect or forge private variables allocated in an enclosing block (the *snapback* and *locality* equivalences hold).

Operational step-indexed and logical-relation characterizations similarly prove representation independence for higher-order languages with dynamically allocated local references.

## Depends on

- [Idealized Algol and functor-category semantics](idealized-algol-and-functor-category-semantics.md)
- [Fundamental](../relational-parametricity-for-pure-system-f/fundamental.md)

## Proof depends on

- [Idealized Algol and functor-category semantics](idealized-algol-and-functor-category-semantics.md)
- [Fundamental](../relational-parametricity-for-pure-system-f/fundamental.md)

## Sources

- A. M. Pitts and I. D. B. Stark, "Operational Reasoning for Functions with Local State", in *Higher Order Operational Techniques in Semantics (HOOTS)*, Cambridge University Press, 1998, pp. 227–273, [Cambridge Core](https://www.cl.cam.ac.uk/~amp12/papers/operfl/operfl.pdf), Sections 2–5.
- A. M. Pitts, "Parametric Polymorphism and Operational Equivalence", *Mathematical Structures in Computer Science* 10(3), 2000, pp. 321–359, [DOI 10.1017/S0960129500003066](https://doi.org/10.1017/S0960129500003066), Sections 3–5.
