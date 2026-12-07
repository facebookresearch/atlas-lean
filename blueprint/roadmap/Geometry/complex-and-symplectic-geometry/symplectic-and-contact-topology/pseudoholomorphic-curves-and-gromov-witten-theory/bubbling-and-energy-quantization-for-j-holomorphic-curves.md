# Energy quantization and bubbling-off of $J$-holomorphic spheres

On a closed symplectic manifold, nonconstant $J$-holomorphic spheres have energy bounded below by a uniform positive quantum $\hbar > 0$, and any gradient blow-up in a bounded-energy sequence of $J$-holomorphic curves rescales to a nonconstant sphere carrying at least $\hbar$ energy.

Let $(M, \omega)$ be a closed symplectic manifold with smooth $\omega$-tame almost complex structure $J$ (or a $C^\infty$-convergent sequence $J_\nu \to J$ of $\omega$-tame structures).

1. **Energy quantization:** There exists a constant $\hbar = \hbar(M, \omega, J) > 0$ such that every nonconstant $J$-holomorphic sphere $v : S^2 \to M$ has symplectic energy $E(v) \ge \hbar$.

2. **Bubbling-off theorem:** Let $u_\nu : B_1(0) \to M$ be a sequence of $J_\nu$-holomorphic disks with uniformly bounded energy $\sup_\nu E(u_\nu) < \infty$ whose derivatives blow up at a sequence $z_\nu \to 0$: $|du_\nu(z_\nu)| \to \infty$. Then, after adjusting centers and radii via Hofer's complete-metric-space rescaling lemma and passing to a subsequence, there exist $z'_\nu \to 0$ and $\delta_\nu \downarrow 0$ with $\delta_\nu |du_\nu(z'_\nu)| \to \infty$ such that the rescaled maps $v_\nu(w) = u_\nu(z'_\nu + w / |du_\nu(z'_\nu)|)$ converge in $C^\infty_{\mathrm{loc}}(\mathbb C, M)$ to a nonconstant $J$-holomorphic plane $v : \mathbb C \to M$ of finite energy. By removal of singularities, $v$ extends across $\infty$ to a nonconstant $J$-holomorphic sphere $\tilde v : S^2 \to M$ with $E(\tilde v) \ge \hbar$.

## Depends on

- [Energy–area identity for $J$-holomorphic curves](energy-identity-for-j-holomorphic-curves.md)

## Proof depends on

- [Energy–area identity for $J$-holomorphic curves](energy-identity-for-j-holomorphic-curves.md)
- [Mean-value inequality for $J$-holomorphic curves](mean-value-inequality-for-j-holomorphic-curves.md)
- [Removal of singularities for $J$-holomorphic curves](removal-of-singularities-for-j-holomorphic-curves.md)

## Expansion

The $C^\infty_{\mathrm{loc}}$ convergence of the rescaled maps in item 2 uses the compactness of $J_\nu$-holomorphic curves with uniformly bounded derivatives (McDuff–Salamon, Appendix B.4), which no page states yet; it needs a planned page before this node is ready.

## Sources

- D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS Colloquium Publications 52, American Mathematical Society, 2012, [doi:10.1090/coll/052](https://doi.org/10.1090/coll/052), Proposition 4.1.4 (Energy quantization), Lemma 4.6.4 (Hofer's lemma), and §4.2 (Bubbling analysis).
- M. Gromov, *Pseudo holomorphic curves in symplectic manifolds*, Invent. Math. 82 (1985), 307–347, [doi:10.1007/BF01388806](https://doi.org/10.1007/BF01388806), §1.5 (Bubbling-off of holomorphic spheres).
