# Finite-index subfactors of property-Γ ultraproducts are not group von Neumann algebras

**Theorem (Ma, Theorem 1.1).** Let $(M_n,\tau_n)_{n\geq 1}$ be a sequence of II$_1$ factors with property $\Gamma$, and let $\omega$ be a free ultrafilter on $\mathbb N$. If $N$ is a subfactor of finite Jones index in the tracial ultraproduct $\prod_\omega M_n$, then $N$ is not isomorphic to $L(G)$ for any discrete group $G$, where $L(G)$ denotes the group von Neumann algebra of $G$.

Here property $\Gamma$ for a II$_1$ factor $(M,\tau)$ means that for every finite $F\subseteq M$ and every $\varepsilon>0$ there is a unitary $u\in M$ with $\tau(u)=0$ and $\|ux-xu\|_2<\varepsilon$ for every $x\in F$, with $\|x\|_2=\tau(x^*x)^{1/2}$ (Ma, §1, p. 1).

**Proof outline (Ma, proof of Theorem 1.1, pp. 7–8).** The ultraproduct has property $\Gamma$ and is countably saturated. If a separable subalgebra had separable relative commutant, the approximately central trace-zero unitaries, which converge ultraweakly to zero, would give approximate solutions to the requirements of commuting with the subalgebra and being trace-orthogonal to the relative commutant. Using countable dense test sets, saturation gives a unitary in the commutant orthogonal to the commutant, which is impossible. For a normal trace-preserving automorphism of a separable abelian subalgebra, the inclusion and the inclusion composed with the automorphism are unitarily conjugate on each finite-dimensional subalgebra. Finite-dimensional approximation and saturation give one implementing unitary on the whole abelian subalgebra. These are the two hypotheses of Proposition 2.3.

Taking a constant sequence $M_n=M$ and the index-one inclusion $N=M^\omega$ excludes group von Neumann algebra models of $M^\omega$ when $M$ has property $\Gamma$. In particular this applies to the hyperfinite II$_1$ factor $\mathcal R$ (Ma, §1, p. 2, paragraph after Theorem 1.1).

## Depends on

- [Tracial-ultraproduct conventions](../tracial-ultraproduct-conventions.md)

## Proof depends on

- [A finite-index obstruction to group von Neumann algebras](finite-index-obstruction-to-group-von-neumann-algebras.md)

## Sources

- M. Ma, [The ultrapower $\mathcal R^\omega$ is not a group factor](https://arxiv.org/pdf/2611.04926v1), arXiv:2611.04926v1, §1, definition of property $\Gamma$ (p. 1), Theorem 1.1 and the following paragraph (p. 2), and §2, proof of Theorem 1.1 (pp. 7–8).
