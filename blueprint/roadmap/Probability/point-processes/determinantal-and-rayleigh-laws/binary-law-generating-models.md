# Strongly Rayleigh generating polynomials and determinantal cylinder laws

**Strongly Rayleigh laws.** Borcea, Brändén and Liggett define:

> Denote by $\mathfrak{P}_n$, $n \in \mathbb{N}$, the set of all probability measures on the Boolean algebra $2^{[n]}$. […] Let $\mathcal{P}_n$ be the set of all multi-affine polynomials in $n$ variables $f(z_1, \dots, z_n)$ with non-negative coefficients such that $f(\mathbf{1}) = 1$, where $\mathbf{1} = (1, \dots, 1) \in \mathbb{R}^n$ denotes the “all ones vector”. There is a 1-1 correspondence between $\mathfrak{P}_n$ and $\mathcal{P}_n$: if $\mu \in \mathfrak{P}_n$ we may form its generating polynomial, namely
>
> $$g_{\mu}(z) = \int z^S d\mu(S) = \sum_{S \subseteq [n]} \mu(S)z^S, \quad z = (z_1, \dots, z_n), \quad z^S := \prod_{i \in S} z_i,$$

(§2.1, pp. 4–5),

> A polynomial $f \in \mathbb{C}[z_1, \dots, z_n]$ is called stable if $f(z_1, \dots, z_n) \neq 0$ whenever $\mathfrak{Im}(z_j) > 0$ for $1 \le j \le n$. A stable polynomial with all real coefficients is called real stable.

(Definition 2.9, p. 9), and

> A measure $\mu \in \mathfrak{P}_n$ is called strongly Rayleigh if its generating polynomial $g_{\mu} \in \mathcal{P}_n$ is (real) stable.

(Definition 2.10, p. 9), and, for a countably infinite index set,

> Let $\mu$ be a probability measure on $2^E$, where $E$ is a countably infinite set satisfying […] for all $x \in E$ the set $\{T \in 2^E : x \in T\}$ is measurable. Let $\mathcal{P}$ be a property defined for measures on power-sets of finite sets. We say that $\mu$ has property $\mathcal{P}$ provided that the projection of $\mu$ to all finite subsets of $E$ has property $\mathcal{P}$.

(Definition 2.13, pp. 10–11; the elision is the condition's label "(A):").

**Determinantal laws.** Lyons defines:

> suppose that $E$ is a finite or countable set and that $Q$ is an $E \times E$ matrix. For a subset $A \subseteq E$, let $Q{\restriction}A$ denote the submatrix of $Q$ whose rows and columns are indexed by $A$. If $S$ is a random subset of $E$ with the property that for all finite $A \subseteq E$, we have $\mathbf{P}[A \subseteq S] = \det(Q{\restriction}A)$, […] then we call $\mathbf{P}$ a determinantal probability measure.

(§1, equation (1.1), whose label is elided), and

> We call $Q$ a positive contraction if $Q$ is a self-adjoint operator on $\ell^2(E)$ such that for all $u \in \ell^2(E)$, we have $0 \le (Qu, u) \le (u, u)$.

(§8).

**Invariance and factors of IID.** For a group $\Gamma$ acting on $E$, Lyons calls a kernel $K$ "$\Gamma$-invariant, i.e., $K(\gamma x, \gamma y) = K(x, y)$ for all $\gamma \in \Gamma$, $x \in E$, and $y \in E$" (ICM 2014, §5, p. 157), and defines:

> Let $\Gamma$ be a group and $X$ and $Y$ be two sets on which $\Gamma$ acts. A map $\phi: X \to Y$ is called $\Gamma$-equivariant if $\phi$ intertwines the actions of $\Gamma$: $\phi(\gamma x) = \gamma(\phi(x))$ ($\gamma \in \Gamma$, $x \in X$). If $X$ and $Y$ are both measurable spaces, then a $\Gamma$-equivariant measurable $\phi$ is called a $\Gamma$-factor. Let $\mu$ be a measure on $X$. If $\phi$ is a $\Gamma$-factor, then the push-forward measure $\phi_*\mu$ is called a $\Gamma$-factor of $\mu$. The measure $\mu$ is $\Gamma$-invariant if $\mu(\gamma B) = \mu(B)$ ($\gamma \in \Gamma$, $B \subseteq X$ measurable).

(Factors of IID on trees, §1). There, for factors whose domain is the product of Lebesgue measures on $[0, 1]$ indexed by the vertices of a regular tree, "Since the domain space is product measure, or IID, such a $\phi$ is called a factor of IID, or FIID for short" (§1). On this page $\Gamma$ is a countable group acting on $E = \Gamma$ by left multiplication, and a factor of IID has domain $[0, 1]^\Gamma$ with the product of Lebesgue measures.

## Remarks

**The source's claims beyond the statement above.**

> Suppose $\Gamma$ is a group that acts on $E$ and that $K$ is $\Gamma$-invariant, i.e., $K(\gamma x, \gamma y) = K(x, y)$ for all $\gamma \in \Gamma$, $x \in E$, and $y \in E$. (This is equivalent to the operator $K$ being $\Gamma$-equivariant.) Then the probability measure $\mathbf{P}^K$ is $\Gamma$-invariant.

— R. Lyons, "Determinantal probability: basic properties and conjectures", ICM 2014, §5, p. 157.

> Conversely, it is known (see, e.g., Section 8) that there is a determinantal probability measure corresponding to $Q$ if $Q$ is the matrix of a positive contraction on $\ell^2(E)$.

— R. Lyons, "Determinantal probability measures", §1.

> Suppose that $\mu$ is a determinantal measure on $2^{[n]}$ whose corresponding matrix is a positive contraction. Then $\mu$ is strongly Rayleigh.

— J. Borcea, P. Brändén and T. M. Liggett, arXiv:0707.2340v2, Proposition 3.5, p. 18.

## Expansion

Statement prerequisites:

- [Real stable polynomials](../../../Algebra/zeros-of-polynomials/stable-polynomials/is-real-stable.md)

## Sources

- J. Borcea, P. Brändén and T. M. Liggett, "Negative dependence and the geometry of polynomials", *J. Amer. Math. Soc.* 22 (2009), 521–567, <https://doi.org/10.1090/S0894-0347-08-00618-8>; arXiv:0707.2340v2: §2.1 (pp. 4–5), Definitions 2.9 and 2.10 (p. 9), Definition 2.13 (pp. 10–11), Proposition 3.5 (p. 18).
- R. Lyons, "Determinantal probability measures", *Publ. Math. Inst. Hautes Études Sci.* 98 (2003), 167–212, <https://doi.org/10.1007/s10240-003-0016-0>; arXiv:math/0204325v4: §1 and §8.
- R. Lyons, "Determinantal probability: basic properties and conjectures", Proceedings of the International Congress of Mathematicians, Seoul, 2014: §5, p. 157; arXiv:1406.2707.
- R. Lyons, "Factors of IID on trees", *Combin. Probab. Comput.* 26 (2017), 285–300, <https://doi.org/10.1017/S096354831600033X>: §1.
