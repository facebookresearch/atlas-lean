# Kashiwara–Schapira involutivity theorem for microsupport

For every bounded complex of sheaves $F \in D^b(\mathbf{k}_X)$ on a smooth manifold $X$, the microsupport $\operatorname{SS}(F) \subseteq T^*X$ is an involutive (coisotropic) subset of the symplectic manifold $(T^*X, \omega)$, a purely topological-symplectic theorem proved without differential operators.

Let $S \subseteq T^*X$ be a locally closed subset, let $p \in S$, and let $H \colon T^*_p(T^*X) \xrightarrow{\sim} T_p(T^*X)$ be the Hamiltonian isomorphism induced by $\omega$. Recall the Whitney normal cone $C_p(S, S) \subseteq T_p(T^*X)$ (limits of $c_k(q_k - q'_k)$ with $q_k, q'_k \in S$, $q_k, q'_k \to p$, $c_k > 0$) and the tangent cone $C_p(S) \subseteq T_p(T^*X)$ (limits of $c_k(q_k - p)$ with $q_k \in S$, $q_k \to p$, and $c_k > 0$). Following Kashiwara–Schapira Definition 6.5.1, $S$ is *involutive* (coisotropic) at $p$ if for every covector $\theta \in T^*_p(T^*X)$ vanishing on $C_p(S, S)$, its Hamiltonian vector satisfies

$$
H(\theta) \in C_p(S)
$$

(equivalently $(C_p(S, S))^\omega \subseteq C_p(S)$).

**Theorem (Kashiwara–Schapira involutivity).** For every $C^\infty$ manifold $X$, every commutative unital ring $\mathbf{k}$, and every $F \in D^b(\mathbf{k}_X)$, the microsupport $\operatorname{SS}(F)$ is involutive at every point of $\operatorname{SS}(F)$.

In particular, at every smooth point $\rho$ of a locally closed smooth submanifold $V \subseteq T^*X$ open in $\operatorname{SS}(F)$, the tangent space $T_\rho V$ is coisotropic ($(T_\rho V)^\omega \subseteq T_\rho V$), and consequently $\dim V \ge \dim X$.

## Depends on

- [Kashiwara–Schapira microsupport $\operatorname{SS}(F)$](kashiwara-schapira-microsupport.md)
- [Canonical symplectic structure and Hamilton vector fields on $T^*X$](../../../Analysis/operator-theory/fourier-integral-operators/canonical-symplectic-structure-on-cotangent-bundle.md)

## Proof depends on

- [Kashiwara–Schapira microsupport $\operatorname{SS}(F)$](kashiwara-schapira-microsupport.md)
- [Functorial microsupport bounds under direct and inverse images](functorial-microsupport-estimates.md)
- [Microlocal Morse lemma (non-characteristic deformation)](microlocal-morse-lemma.md)

## Sources

- Masaki Kashiwara and Pierre Schapira, *Sheaves on Manifolds*, Grundlehren der mathematischen Wissenschaften 292, Springer, 1990, Section 6.5 (Definition 6.5.1 and Theorem 6.5.4), [DOI: 10.1007/978-3-662-02661-8](https://doi.org/10.1007/978-3-662-02661-8).
