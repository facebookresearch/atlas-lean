# Principle of Langlands functoriality

Given connected reductive groups $H$ and $G$ over a number field $K$ with $G$ quasi-split and an $L$-homomorphism $\rho \colon {}^L H \to {}^L G$, the global Langlands functoriality conjecture predicts that every automorphic representation $\pi$ of $H(\mathbb{A}_K)$ transfers to an automorphic representation $\Pi$ of $G(\mathbb{A}_K)$ matching unramified Satake parameters via $\rho$.

Let $K$ be a number field, and let $H$ and $G$ be connected reductive algebraic groups over $K$, with $G$ assumed **quasi-split** over $K$. Let ${}^L H = \widehat{H}(\mathbb{C}) \rtimes \mathrm{Gal}(\bar{K}/K)$ and ${}^L G = \widehat{G}(\mathbb{C}) \rtimes \mathrm{Gal}(\bar{K}/K)$ be their Langlands $L$-groups. An **$L$-homomorphism** is a continuous group homomorphism $\rho \colon {}^L H \to {}^L G$ compatible with the projections to $\mathrm{Gal}(\bar{K}/K)$ whose restriction to $\widehat{H}(\mathbb{C}) \to \widehat{G}(\mathbb{C})$ is a homomorphism of complex algebraic groups.

**Conjecture (Global Langlands Functoriality Principle).** For every irreducible automorphic representation $\pi = \bigotimes'_v \pi_v$ of $H(\mathbb{A}_K)$ (or, in the refined packet formulation, every global $L$-packet $\Pi(\pi)$), there exists an irreducible automorphic representation $\Pi = \bigotimes'_v \Pi_v$ of $G(\mathbb{A}_K)$ that is a **weak functorial transfer** of $\pi$ along $\rho$: for almost all finite places $v$ of $K$ where $H$, $G$, $\pi_v$, and $\Pi_v$ are unramified, the Satake parameters satisfy

$$A_{\Pi_v} \rtimes \mathrm{Frob}_v \;\sim_{\widehat{G}(\mathbb{C})}\; \rho\bigl(A_{\pi_v} \rtimes \mathrm{Frob}_v\bigr)$$

in ${}^L G_v$, and consequently for every algebraic representation $r$ of ${}^L G$ the partial Langlands $L$-functions agree:

$$L^S(s, \Pi, r) = L^S(s, \pi, r \circ \rho).$$

Role of the quasi-split hypothesis: without assuming $G$ is quasi-split, transfers need not exist (for example, the trivial $L$-homomorphism from $\mathrm{GL}_2$ to a quaternion division algebra $D^\times$ transfers only representations of $\mathrm{GL}_2(\mathbb{A}_K)$ that are discrete series at the ramified places of $D$, as in the Jacquet–Langlands correspondence). Established landmark instances include cyclic base change and automorphic induction for $\mathrm{GL}_n$, the Gelbart–Jacquet $\mathrm{Sym}^2$ lift, the Kim–Shahidi $\mathrm{Sym}^3$ and $\mathrm{Sym}^4$ lifts, and Arthur's endoscopic transfer from classical groups to $\mathrm{GL}_N$.

## Expansion

The same statement with Weil-form $L$-groups ${}^L H = \widehat{H}(\mathbb{C}) \rtimes W_K$ and $L$-homomorphisms over $W_K$ is not settled by a source checked at review (Arthur and Langlands use the Galois form), so it is kept out of the statement.

Decompose into: (1) formal definition of $L$-homomorphisms $\rho \colon {}^L H \to {}^L G$ and the local unramified transfer $\rho^*$ from $\mathcal{H}(G(K_v), K_{G,v})$ to $\mathcal{H}(H(K_v), K_{H,v})$ via the Satake isomorphism; (2) weak vs. strong functoriality predicates and compatibility of partial $L$-functions; (3) local functoriality at archimedean places (Langlands classification) and unramified non-archimedean places; and (4) linkage to established proved instances (cyclic base change, automorphic induction, $\mathrm{Sym}^2/\mathrm{Sym}^3/\mathrm{Sym}^4$, and endoscopy).

## Depends on

- [Automorphic Langlands L-function attached to an L-group representation](automorphic-langlands-l-function.md), for partial Langlands $L$-functions $L^S(s, \pi, r)$ and $L$-groups
- [Tensor product theorem for automorphic representations](../automorphic-forms-on-reductive-groups/tensor-product-theorem.md), for the restricted tensor-product factorization of automorphic representations
- [Base change and automorphic induction for GLₙ](../automorphic-representations-of-gl-n/base-change-and-automorphic-induction-for-gl-n.md), for established cyclic base change and automorphic induction instances

## Proof depends on

- [Automorphic Langlands L-function attached to an L-group representation](automorphic-langlands-l-function.md), for the equality of partial Euler products $L^S(s, \Pi, r) = L^S(s, \pi, r \circ \rho)$
- [Cartan decomposition and Satake isomorphism for special maximal compact subgroups](../../reductive-groups-over-local-fields/representations-of-p-adic-reductive-groups/cartan-decomposition-and-satake-isomorphism.md), for unramified Satake parameters and the induced map on spherical Hecke algebras

## Sources

- R. P. Langlands, "Problems in the theory of automorphic forms", Lecture Notes in Math. 170, Springer, 1970, §2, pp. 18–26 ([DOI](https://doi.org/10.1007/BFb0079065)).
- A. Borel, "Automorphic L-functions", Proc. Sympos. Pure Math. 33, Part 2, AMS, 1979, §15–§17, pp. 50–56 ([AMS](https://www.ams.org/books/pspum/033.2/)).
- J. Arthur, "The principle of functoriality", Bull. Amer. Math. Soc. (N.S.) 40 (2003), 39–53 ([DOI](https://doi.org/10.1090/S0273-0979-02-00963-1)).
