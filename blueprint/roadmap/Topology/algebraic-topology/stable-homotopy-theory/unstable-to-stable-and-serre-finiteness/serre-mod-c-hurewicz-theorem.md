# Serre mod-class Hurewicz and Whitehead theorems

For a simply connected space $X$ and an acyclic Serre class $\mathcal{C}$ of abelian groups closed under tensor and torsion products, $\pi_i(X) \in \mathcal{C}$ for all $1 \le i < n$ if and only if $\widetilde{H}_i(X; \mathbb{Z}) \in \mathcal{C}$ for all $1 \le i < n$, in which case the Hurewicz homomorphism $\pi_n(X) \to H_n(X; \mathbb{Z})$ is a $\mathcal{C}$-isomorphism.

Let $\mathcal{C}$ be a **Serre class** of abelian groups (a nonempty class closed under subgroups, quotients, and extensions) satisfying Serre's axioms (II$_A$) and (III): $\mathcal{C}$ is closed under $\otimes_{\mathbb{Z}}$ and $\operatorname{Tor}_1^{\mathbb{Z}}$, and for every $A \in \mathcal{C}$ and $q \ge 1$, the homology groups $H_q(K(A, 1); \mathbb{Z})$ belong to $\mathcal{C}$ (equivalently $H_q(K(A, n); \mathbb{Z}) \in \mathcal{C}$ for all $n, q \ge 1$). Standard examples are the class of finite abelian groups, the class of finitely generated abelian groups, and the class of finite abelian groups of order prime to a given set of primes. A homomorphism $f \colon A \to B$ is a **$\mathcal{C}$-isomorphism** if $\ker f \in \mathcal{C}$ and $\operatorname{coker} f \in \mathcal{C}$.

1. (**Mod-$\mathcal{C}$ Hurewicz theorem.**) Let $X$ be a simply connected space and $n \ge 2$. Then $\pi_i(X) \in \mathcal{C}$ for all $1 \le i < n$ if and only if $H_i(X; \mathbb{Z}) \in \mathcal{C}$ for all $1 \le i < n$. When either condition holds, the Hurewicz map $h_n \colon \pi_n(X) \to H_n(X; \mathbb{Z})$ is a $\mathcal{C}$-isomorphism, and $h_{n+1} \colon \pi_{n+1}(X) \to H_{n+1}(X; \mathbb{Z})$ is a $\mathcal{C}$-epimorphism.
2. (**Mod-$\mathcal{C}$ Whitehead theorem.**) Let $f \colon X \to Y$ be a map between simply connected spaces and $n \ge 2$. Then $f_* \colon \pi_i(X) \to \pi_i(Y)$ is a $\mathcal{C}$-isomorphism for $i < n$ and a $\mathcal{C}$-epimorphism for $i = n$ if and only if $f_* \colon H_i(X; \mathbb{Z}) \to H_i(Y; \mathbb{Z})$ has the same property.

## Expansion

Decompose Serre's proof into: (1) verification that the classes of finite abelian groups, finitely generated abelian groups, and finite abelian groups of order prime to a given set of primes satisfy Serre's axioms (II$_A$) and (III) (using the Bar/Eilenberg–MacLane computation of $H_*(K(A, 1); \mathbb{Z})$); (2) the Serre spectral sequence preservation lemma for fibrations whose base and fiber homology belong to $\mathcal{C}$; (3) inductive passage from $K(A, 1)$ to $K(A, n)$ via the path-loop fibration $K(A, n-1) \to PK(A, n) \to K(A, n)$; and (4) the Whitehead tower / mapping-fiber induction yielding the mod-$\mathcal{C}$ Hurewicz and Whitehead theorems.

## Depends on

- [Hurewicz theorem for (n−1)-connected spaces, n ≥ 2](../../homology-cohomology/hurewicz-theorem/hurewicz-theorem.md)
- [Homological Leray–Serre spectral sequence](../../spectral-sequences/homological-serre-spectral-sequence.md)
- [Eilenberg–MacLane space](../../higher-homotopy/is-eilenberg-maclane-space.md)

## Proof depends on

- [Hurewicz theorem for (n−1)-connected spaces, n ≥ 2](../../homology-cohomology/hurewicz-theorem/hurewicz-theorem.md)
- [Relative Hurewicz theorem: if (X, A) is (n−1)-connected with A simply connected and nonempty and n ≥ 2, then H_i(X, A) = 0 for i < n and the Hurewicz map π_n(X, A) → H_n(X, A) is an isomorphism](../../homology-cohomology/hurewicz-theorem/relative-hurewicz-theorem.md)
- [Homological Leray–Serre spectral sequence](../../spectral-sequences/homological-serre-spectral-sequence.md)
- [Long exact sequence of homotopy groups of a Serre fibration](fibration-homotopy-long-exact-sequence.md)
- [Eilenberg–MacLane space](../../higher-homotopy/is-eilenberg-maclane-space.md)

## Sources

- J.-P. Serre, [“Groupes d'homotopie et classes de groupes abéliens”](https://doi.org/10.2307/1969789), *Annals of Mathematics* **58** (1953), 258–294, Chapter I and Chapter III, Theorems 1 and 3.
- J. McCleary, [*A User's Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289), 2nd ed., Cambridge University Press, 2001, Chapter 10, Theorems 10.6 and 10.7.
