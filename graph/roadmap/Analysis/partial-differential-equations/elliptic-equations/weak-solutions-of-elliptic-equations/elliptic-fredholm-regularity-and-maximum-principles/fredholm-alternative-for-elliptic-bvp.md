# Fredholm alternative for second-order linear elliptic boundary-value problems

For a general uniformly elliptic divergence-form operator on a bounded open domain, either the homogeneous Dirichlet problem has a unique weak solution for every $L^2$ right-hand side or the homogeneous equation has a nontrivial finite-dimensional kernel.

Let $U \subseteq \mathbb{R}^n$ be a bounded open set and let $L$ be a uniformly elliptic divergence-form operator with $a^{ij}, b^i, c \in L^\infty(U)$ and associated bilinear form $B$ on $H^1_0(U)$ and formal adjoint $L^*$ (with form $B^*[u, v] = B[v, u]$). Then precisely one of the following holds:

1. For every $f \in L^2(U)$ there exists a unique weak solution $u \in H^1_0(U)$ of $Lu = f$.
2. The nullspace $N = \{u \in H^1_0(U) : Lu = 0\}$ is finite-dimensional and nonzero, $\dim N = \dim N^*$ where $N^* = \{v \in H^1_0(U) : L^* v = 0\}$, and $Lu = f$ admits a weak solution $u \in H^1_0(U)$ if and only if $(f, v)_{L^2(U)} = 0$ for every $v \in N^*$.

Moreover, the set of real eigenvalues $\Sigma$ for which $Lu = \lambda u$ has a nontrivial solution in $H^1_0(U)$ is at most countable with no finite accumulation point. The proof shifts $L$ by $\gamma I$ via Gårding's inequality and Lax–Milgram to obtain a bounded inverse $L_\gamma^{-1} : L^2(U) \to H^1_0(U)$, composes with the compact Rellich–Kondrachov embedding $H^1_0(U) \hookrightarrow\hookrightarrow L^2(U)$ to form a compact operator $K = \gamma L_\gamma^{-1}$ on $L^2(U)$, applies the Riesz–Schauder Fredholm alternative and adjoint range characterization, and obtains $\dim N = \dim N^*$ from homotopy invariance of the Fredholm index along $t \mapsto I - t K$.

## Depends on

- [Weak solution of a divergence-form elliptic equation](../is-weak-solution-on.md)
- [Sobolev space $H^1_0(U)$](../mem-h10-on.md)
- [Dual Sobolev space H^{-1}(U)](../../../../function-spaces/sobolev-spaces-and-variational-foundations/dual-sobolev-space-h-minus-one.md)

## Proof depends on

- [Gårding energy inequality for divergence-form elliptic bilinear forms](garding-energy-inequality-for-elliptic-forms.md)
- [Rellich–Kondrachov compactness theorem on bounded C¹ domains](../../../../function-spaces/sobolev-spaces-and-variational-foundations/rellich-kondrachov-compactness-on-domains.md)
- [Solution of a coercive variational problem](../../../../numerical-analysis/discretization-of-differential-equations/finite-element-methods/c-a-s-lemma/variational-solution.md)
- [Fredholm alternative, Riesz–Schauder form](../../../../operator-theory/compact-and-fredholm/riesz-schauder-theory/fredholm-alternative.md)
- [Riesz–Schauder theorem on a Hilbert space](../../../../operator-theory/compact-and-fredholm/riesz-schauder-theory/range-eq-orthogonal-ker-adjoint.md)
- [Fredholm index is constant along a globally continuous path](../../../../operator-theory/compact-and-fredholm/homotopy-invariance-of-the-fredholm-index/index-eq-of-continuous-path.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 6.2.3, Theorem 4 (Second existence theorem for weak solutions), pp. 320–322.
- [D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*, Springer, 2001](https://doi.org/10.1007/978-3-642-61798-0), Section 8.2, Theorem 8.6, p. 182.
