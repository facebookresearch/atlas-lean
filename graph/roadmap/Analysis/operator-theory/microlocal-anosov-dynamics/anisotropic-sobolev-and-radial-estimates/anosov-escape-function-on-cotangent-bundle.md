# Existence of a Faure–Sjöstrand escape function on the cotangent bundle

Every smooth Anosov flow on a closed manifold $M$ admits a smooth order function $m \in C^\infty(S^*M; [-1, 1])$ that equals $+1$ near the radial source $S^*E_s^*$, equals $-1$ near the radial sink $S^*E_u^*$, satisfies $H_p m \le 0$ everywhere, and decreases strictly along $H_p$ away from radial and elliptic neighborhoods.

Let $\varphi_t = e^{tX}$ be a smooth Anosov flow on a closed smooth manifold $M$ with principal symbol $p(x, \xi) = \langle \xi, X(x) \rangle$, Hamiltonian vector field $H_p$, characteristic set $\Sigma_p = p^{-1}(0) \setminus 0$, and source/sink subbundles $S^*E_s^*, S^*E_u^* \subset S^*M$. Let $U_s, U_u, U_0 \subset S^*M$ be arbitrarily small open neighborhoods of $S^*E_s^*$, $S^*E_u^*$, and $S^*E_0^*$, respectively, having pairwise disjoint closures, with $\overline{U}_0 \cap \kappa(\Sigma_p) = \emptyset$.

**Theorem (Faure–Sjöstrand escape function).** There exist a smooth order function $m \in C^\infty(S^*M; [-1, 1])$ (identified with its $0$-homogeneous lift to $T^*M \setminus 0$), an adapted smooth $1$-homogeneous fiber norm $|\cdot|_{\mathrm{ad}}$ on $T^*M \setminus 0$ (smoothed near $\xi = 0$ to $\langle \xi \rangle_{\mathrm{ad}} \ge 1$), and constants $c_0, c_1, c_2 > 0$ such that:

- $m(x, \xi) = +1$ in a neighborhood of $S^*E_s^*$ inside $U_s$, and $m(x, \xi) = -1$ in a neighborhood of $S^*E_u^*$ inside $U_u$;
- $H_p m(x, \xi) \le 0$ for all $(x, \xi) \in T^*M \setminus 0$;
- $H_p m(x, \xi) \le -c_0 < 0$ on $S^*M \setminus (U_s \cup U_u \cup U_0)$ (in particular, strictly negative throughout $\kappa(\Sigma_p) \setminus (U_s \cup U_u)$);
- for the adapted **escape function** $G_m(x, \xi) := m(x, \xi) \log \langle \xi \rangle_{\mathrm{ad}}$, one has $H_p G_m(x, \xi) \le -c_1 \log \langle \xi \rangle_{\mathrm{ad}}$ for large $|\xi|$ on conic subsets of $\Sigma_p$ disjoint from $U_s \cup U_u$, and $H_p G_m(x, \xi) \le -c_2 < 0$ for large $|\xi|$ near $S^*E_s^*$ and $S^*E_u^*$ (since the adapted norm has $C = 1$ so $H_p \log |\xi|_{\mathrm{ad}} < 0$ near $S^*E_s^*$ and $> 0$ near $S^*E_u^*$).

## Depends on

- [Symplectic lift of an Anosov flow and cotangent hyperbolicity](symplectic-lift-and-cotangent-hyperbolicity.md)

## Proof depends on

- [Symplectic lift of an Anosov flow and cotangent hyperbolicity](symplectic-lift-and-cotangent-hyperbolicity.md)

## Sources

- F. Faure and J. Sjöstrand, *Upper bound on the density of Ruelle resonances for Anosov flows*, Comm. Math. Phys. 308 (2011), no. 2, 325–364, Lemma 1.2 and Appendix A, [DOI: 10.1007/s00220-011-1349-z](https://doi.org/10.1007/s00220-011-1349-z).
- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), no. 3, 543–577, Lemma C.1, [DOI: 10.24033/asens.2290](https://doi.org/10.24033/asens.2290).
