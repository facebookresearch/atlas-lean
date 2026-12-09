# Classification of unstable cohomology operations

For all abelian groups $G, H$ and integers $n \ge 1$, $m \ge 0$, evaluation on the fundamental class $\iota_n \in H^n(K(G, n); G)$ defines a natural bijection from the set of all unstable cohomology operations of type $(G, n; H, m)$ to the cohomology group $H^m(K(G, n); H)$.

Let $\mathcal{O}(G, n; H, m)$ denote the set of unstable cohomology operations $\theta \colon H^n(-; G) \Rightarrow H^m(-; H)$ on CW complexes. Fix a CW model of $K(G, n)$ with fundamental class $\iota_n \in H^n(K(G, n); G)$. The evaluation map

$$
\operatorname{ev} \colon \mathcal{O}(G, n; H, m) \longrightarrow H^m(K(G, n); H), \qquad \theta \longmapsto \theta_{K(G, n)}(\iota_n),
$$

is a bijection. Its inverse sends a class $\alpha \in H^m(K(G, n); H)$ to the operation $\theta_\alpha$ defined on any CW complex $X$ and any $x \in H^n(X; G)$ by $\theta_\alpha(x) = f_x^*(\alpha)$, where $[f_x] \in [X, K(G, n)]$ is the unique homotopy class satisfying $f_x^*(\iota_n) = x$. Similarly, the group of stable cohomology operations of degree $d$ from $G$ to $H$ is naturally isomorphic to the inverse limit $\varprojlim_n \widetilde{H}^{n+d}(K(G, n); H)$ along the suspension-adjoint structure maps $\Sigma K(G, n) \to K(G, n+1)$.

## Depends on

- [Cohomology operations](cohomology-operation.md)
- [Cohomology representability by Eilenberg–MacLane spaces](cohomology-representability-eilenberg-maclane.md)
- [Eilenberg–MacLane space](../../higher-homotopy/is-eilenberg-maclane-space.md)

## Proof depends on

- [Cohomology operations](cohomology-operation.md)
- [Cohomology representability by Eilenberg–MacLane spaces](cohomology-representability-eilenberg-maclane.md)

## Sources

- A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press, 2002, Section 4.3, p. 394, and Section 4.L, p. 490.
- J.-P. Serre, [“Cohomologie modulo 2 des complexes d'Eilenberg–MacLane”](https://doi.org/10.1007/BF02564562), *Commentarii Mathematici Helvetici* **27** (1953), 198–232, Section 1.
