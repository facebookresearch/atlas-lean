# Automorphic Langlands L-function attached to an L-group representation

For a connected reductive group $G$ over a number field $K$, an automorphic representation $\pi = \bigotimes'_v \pi_v$ of $G(\mathbb{A}_K)$, and a finite-dimensional algebraic representation $r$ of ${}^L G$, the partial Langlands $L$-function $L^S(s, \pi, r)$ is the Euler product over $v \notin S$ of $\det(I - q_v^{-s} r(A_{\pi_v} \rtimes \mathrm{Frob}_v))^{-1}$.

Let $K$ be a number field, $G$ a connected reductive group over $K$ with Langlands $L$-group ${}^L G = \widehat{G}(\mathbb{C}) \rtimes \mathrm{Gal}(\bar{K}/K)$, and $\pi = \bigotimes'_v \pi_v$ an irreducible automorphic representation of $G(\mathbb{A}_K)$. Let $S$ be a finite set of places of $K$ containing all archimedean places, all finite places at which $G$ fails to be unramified, and all finite places at which $\pi_v$ fails to have a nonzero $K_v$-fixed vector (for a chosen hyperspecial maximal compact subgroup $K_v \subset G(K_v)$).

For every place $v \notin S$, the local Satake isomorphism associates to the unramified component $\pi_v$ a semisimple $\widehat{G}(\mathbb{C})$-conjugacy class $t_v = A_{\pi_v} \rtimes \mathrm{Frob}_v$ in ${}^L G_v$, where $\mathrm{Frob}_v$ is the Frobenius substitution in $\mathrm{Gal}(\bar{K}_v/K_v)$. Let $r \colon {}^L G \to \mathrm{GL}_m(\mathbb{C})$ be a continuous finite-dimensional representation whose restriction to $\widehat{G}(\mathbb{C})$ is an algebraic homomorphism.

**Definition (Partial automorphic Langlands $L$-function).** For $s \in \mathbb{C}$, the **partial Langlands $L$-function** of $(\pi, r)$ outside $S$ is the Euler product

$$L^S(s, \pi, r) = \prod_{v \notin S} L_v(s, \pi_v, r), \qquad L_v(s, \pi_v, r) = \det\bigl(I_m - q_v^{-s}\,r(A_{\pi_v} \rtimes \mathrm{Frob}_v)\bigr)^{-1},$$

where $q_v$ is the cardinality of the residue field of $K_v$.

**Convergence property.** If $\pi$ occurs in $L^2$ (so is unitary), there exists a real constant $a \ge 0$ depending on $(\pi, r)$ such that every eigenvalue $\lambda$ of $r(t_v)$ satisfies $\lvert \lambda \rvert \le q_v^a$ uniformly for all $v \notin S$ (Langlands, *Problems*); hence there exists $\sigma_0 \in \mathbb{R}$ depending on $(\pi, r)$ such that the product $L^S(s, \pi, r)$ converges absolutely and uniformly on compact subsets of the half-plane $\mathrm{Re}(s) > \sigma_0$, defining a nowhere-vanishing holomorphic function there.

Langlands's meromorphic continuation conjecture predicts that $L^S(s, \pi, r)$ admits a meromorphic continuation to all of $\mathbb{C}$ and, upon supplying local factors at $v \in S$, a functional equation $L(s, \pi, r) = \varepsilon(s, \pi, r) L(1 - s, \pi, r^\vee)$.

## Expansion

The following are stated in Borel (PSPUM 33, §13) but are not settled by a source checked at review, so they are kept out of the statement: the same construction with Weil-form $L$-groups ${}^L G = \widehat{G}(\mathbb{C}) \rtimes W_K$; and the convergence property for every automorphic $\pi$, not only those occurring in $L^2$.

## Depends on

- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for the restricted tensor product $\pi = \bigotimes'_v \pi_v$ with almost all $\pi_v$ unramified
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for unramified Satake parameters $A_{\pi_v}$ at places $v \notin S$
- [Linear algebraic groups over local fields and their groups of rational points](../../reductive-groups-over-local-fields/linear-algebraic-groups-over-local-fields.md), for connected reductive groups and unramified local models

## Proof depends on

- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for finiteness of the ramified place set $S$
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for well-definedness of the conjugacy class $A_{\pi_v}$
- [Automorphic forms, cusp forms and automorphic representations](../automorphic-forms-on-reductive-groups/automorphic-forms-and-automorphic-representations.md), for moderate-growth bounds yielding a right half-plane of absolute convergence

## Sources

- R. P. Langlands, "Problems in the theory of automorphic forms", Lecture Notes in Math. 170, Springer, 1970, §2–§3, pp. 18–31 ([DOI](https://doi.org/10.1007/BFb0079065)).
- A. Borel, "Automorphic L-functions", Proc. Sympos. Pure Math. 33, Part 2, AMS, 1979, pp. 27–61, §7 and §13 ([AMS](https://www.ams.org/books/pspum/033.2/)).
