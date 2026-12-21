# Existence of a Faure–Sjöstrand escape function on the cotangent bundle

Every smooth Anosov flow on a closed manifold $M$ admits a smooth order function $m \in C^\infty(S^*M; [-1, 1])$ that equals $+1$ near the radial source $S^*E_s^*$, equals $-1$ near the radial sink $S^*E_u^*$, and satisfies $H_p m \le 0$ everywhere.

Let $\varphi_t = e^{tX}$ be a smooth Anosov flow on a closed smooth manifold $M$ with principal symbol $p(x, \xi) = \langle \xi, X(x) \rangle$, Hamiltonian vector field $H_p$, and source/sink subbundles $S^*E_s^*, S^*E_u^* \subset S^*M$. Let $U_s, U_u \subset S^*M$ be arbitrarily small open neighborhoods of $S^*E_s^*$ and $S^*E_u^*$ having disjoint closures.

**Theorem (Faure–Sjöstrand escape function).** There exists a smooth order function $m \in C^\infty(S^*M; [-1, 1])$ (identified with its $0$-homogeneous lift to $T^*M \setminus 0$) such that:

- $m(x, \xi) = +1$ in a neighborhood of $S^*E_s^*$ inside $U_s$, and $m(x, \xi) = -1$ in a neighborhood of $S^*E_u^*$ inside $U_u$;
- $H_p m(x, \xi) \le 0$ for all $(x, \xi) \in T^*M \setminus 0$;
- the associated **escape function** is $G_m(x, \xi) := m(x, \xi) \log |\xi|$ for a smooth norm $|\cdot|$ on the fibres of $T^*M$.

## Depends on

- [Symplectic lift of an Anosov flow and cotangent hyperbolicity](symplectic-lift-and-cotangent-hyperbolicity.md)

## Proof depends on

- [Symplectic lift of an Anosov flow and cotangent hyperbolicity](symplectic-lift-and-cotangent-hyperbolicity.md)

## Sources

- F. Faure and J. Sjöstrand, *Upper bound on the density of Ruelle resonances for Anosov flows*, Comm. Math. Phys. 308 (2011), no. 2, 325–364, Lemma 1.2 and Appendix A, [DOI: 10.1007/s00220-011-1349-z](https://doi.org/10.1007/s00220-011-1349-z).
- S. Dyatlov and M. Zworski, *Dynamical zeta functions for Anosov flows via microlocal analysis*, Ann. Sci. Éc. Norm. Supér. (4) 49 (2016), no. 3, 543–577, §3.1, (3.3)–(3.4), and Lemma C.1, [DOI: 10.24033/asens.2290](https://doi.org/10.24033/asens.2290).
