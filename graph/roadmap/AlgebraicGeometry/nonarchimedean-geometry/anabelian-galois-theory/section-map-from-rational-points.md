# Section map from rational points to splittings of $\pi_1^{\mathrm{\acute{e}t}}(X)$

Functoriality of the étale fundamental group associates to every $k$-rational point $x \in X(k)$ a conjugacy class of continuous splittings $s_x : G_k \to \pi_1^{\mathrm{\acute{e}t}}(X, \bar{x})$ of the homotopy exact sequence.

Let $X$ be a quasi-compact, quasi-separated, geometrically connected scheme over a field $k$ with separable closure $k_s$ and homotopy exact sequence

$$1 \longrightarrow \pi_1^{\mathrm{\acute{e}t}}(X_{k_s}, \bar{x}) \longrightarrow \pi_1^{\mathrm{\acute{e}t}}(X, \bar{x}) \xrightarrow{\;p\;} G_k \longrightarrow 1.$$

Let $\mathcal{S}_{\pi_1(X/k)}$ denote the set of $\pi_1^{\mathrm{\acute{e}t}}(X_{k_s}, \bar{x})$-conjugacy classes of continuous group homomorphisms $s : G_k \to \pi_1^{\mathrm{\acute{e}t}}(X, \bar{x})$ satisfying $p \circ s = \operatorname{id}_{G_k}$ (equivalently, the nonabelian continuous cohomology set $H^1(G_k, \pi_1^{\mathrm{\acute{e}t}}(X_{k_s}, \bar{x}))$ once a base section exists).

Each $k$-rational point $x : \operatorname{Spec} k \to X$ induces a morphism on étale fundamental groups $x_* : G_k = \pi_1^{\mathrm{\acute{e}t}}(\operatorname{Spec} k, \bar{k}) \to \pi_1^{\mathrm{\acute{e}t}}(X, x(\bar{k}))$, which after choosing a path between $x(\bar{k})$ and $\bar{x}$ yields a well-defined conjugacy class $[s_x] \in \mathcal{S}_{\pi_1(X/k)}$. The resulting map

$$\kappa_X : X(k) \longrightarrow \mathcal{S}_{\pi_1(X/k)}, \qquad x \longmapsto [s_x],$$

is the **section map** (or **nonabelian Kummer map**) of $X/k$.

## Depends on

- [Homotopy exact sequence for the étale fundamental group](homotopy-exact-sequence-for-etale-fundamental-group.md)

## Proof depends on

None.

## Sources

- Alexander Grothendieck, *Brief an G. Faltings* (27 June 1983), in *Geometric Galois Actions 1*, London Mathematical Society Lecture Note Series 242, Cambridge University Press, 1997, pp. 49–58 ([doi:10.1017/CBO9780511758874.004](https://doi.org/10.1017/CBO9780511758874.004); English translation pp. 285–293, [doi:10.1017/CBO9780511758874.018](https://doi.org/10.1017/CBO9780511758874.018)), pp. 50–53.
- Jakob Stix, *Rational Points and Arithmetic of Fundamental Groups: Evidence for the Section Conjecture*, Lecture Notes in Mathematics 2054, Springer, 2013 ([doi:10.1007/978-3-642-30674-7](https://doi.org/10.1007/978-3-642-30674-7)), Section 1.3 and Chapter 2, pp. 5–12.
