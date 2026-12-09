# Principal bundles and Ehresmann connections

A principal $G$-bundle $\pi : P \to M$ carries a free smooth right action of a Lie group $G$, and an Ehresmann connection is a $\mathfrak{g}$-valued $1$-form $\omega$ on $P$ splitting $TP$ equivariantly into vertical and horizontal subspaces.

Let $M$ be a finite-dimensional smooth manifold and $G$ a finite-dimensional Lie group with Lie algebra $\mathfrak{g} = T_e G$ and adjoint representation $\operatorname{Ad} : G \to \mathrm{GL}(\mathfrak{g})$. A smooth **principal $G$-bundle** $\pi : P \to M$ consists of a smooth manifold $P$, a smooth surjective submersion $\pi : P \to M$, and a smooth right action $R : P \times G \to P$, $(p, g) \mapsto R_g(p) = pg$, that acts freely and transitively on every fiber $\pi^{-1}(x)$ and admits an open cover $\{U_\alpha\}$ of $M$ with $G$-equivariant local trivializations $\psi_\alpha : \pi^{-1}(U_\alpha) \xrightarrow{\sim} U_\alpha \times G$.

Each $A \in \mathfrak{g}$ defines a fundamental vertical vector field $A^\# \in \mathfrak{X}(P)$ by $A^\#(p) = \left.\frac{d}{dt}\right|_{t=0} p \exp(tA)$, giving a canonical isomorphism $\mathfrak{g} \cong V_p P = \ker(T_p \pi)$ at every $p \in P$.

A **principal (Ehresmann) connection** on $P$ is a smooth $\mathfrak{g}$-valued $1$-form $\omega \in \Omega^1(P; \mathfrak{g})$ satisfying:

1. Reproduction of vertical generators: $\omega_p(A^\#(p)) = A$ for every $p \in P$ and $A \in \mathfrak{g}$.
2. Equivariance: $(R_g)^* \omega = \operatorname{Ad}_{g^{-1}} \circ \omega$ for every $g \in G$.

Equivalently, $\omega$ specifies a smooth horizontal distribution $H_p = \ker(\omega_p) \subseteq T_p P$ satisfying $T_p P = V_p P \oplus H_p$ and $(R_g)_*(H_p) = H_{pg}$ for all $p \in P$, $g \in G$. Given a local section $s : U \to P$, the local gauge potential is the pullback $1$-form $A = s^* \omega \in \Omega^1(U; \mathfrak{g})$. The space $\mathcal{A}(P)$ of all smooth connections on $P$ is a nonempty affine space modeled on $\Omega^1(M; \operatorname{ad} P)$, identified with the space of horizontal $\operatorname{Ad}$-equivariant $\mathfrak{g}$-valued $1$-forms on $P$, where $\operatorname{ad} P = P \times_{\operatorname{Ad}} \mathfrak{g}$.

## Depends on

None.

## Proof depends on

None.

## Sources

- M. J. D. Hamilton, *Mathematical Gauge Theory: With Applications to the Standard Model of Particle Physics*, Universitext, Springer, 2017. https://doi.org/10.1007/978-3-319-68439-0, Chapter 4, §4.2 (principal $G$-bundles), and Chapter 5, §§5.1–5.2, Theorem 5.2.2 (Ehresmann connections and connection $1$-forms).
- S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience / Wiley, 1963 (ISBN 978-0-471-15733-5), Chapter II, §1, Proposition 1.1 (principal fiber bundles and connection $1$-forms).
- D. Bleecker, *Gauge Theory and Variational Principles*, Addison-Wesley, 1981 (Dover reprint 2005, ISBN 978-0-486-44546-5), Chapters 1–2 (principal fiber bundles and connections).
