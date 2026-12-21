# Simple and double Hurwitz numbers

Simple and double Hurwitz numbers count automorphism-weighted degree-$d$ branched coverings $f \colon C \to \mathbb{P}^1$ of prescribed genus $g$ and ramification profiles over specified branch points, equivalently counting monodromy factorizations in the symmetric group $S_d$.

Let $d \ge 1$, $g \ge 0$, and let $\mu = (\mu_1, \dots, \mu_n) \vdash d$ be a partition of $d$ of length $n = \ell(\mu)$ (with $|\operatorname{Aut}(\mu)| = \prod_{k \ge 1} m_k(\mu)!$ where $m_k(\mu)$ is the multiplicity of part $k$).

1. **Simple Hurwitz numbers**: fix $r := 2g - 2 + d + n \ge 0$ distinct points $q_1, \dots, q_r \in \mathbb{P}^1 \setminus \{\infty\}$ (the Riemann–Hurwitz count). The **connected simple Hurwitz number** (with unlabeled preimages over $\infty$) is

$$h_{g;\mu} := \sum_{[f]} \frac{1}{|\operatorname{Aut}(f)|} = \frac{1}{d!} \left|\left\{ (\tau_1, \dots, \tau_r) \in T_d^r : \tau_1 \cdots \tau_r \in C_\mu,\; \langle \tau_1, \dots, \tau_r \rangle \text{ transitive on } \{1, \dots, d\} \right\}\right|,$$

where $f \colon C \to \mathbb{P}^1$ runs over isomorphism classes of connected degree-$d$ covers of genus $g$ with ramification profile $\mu$ over $\infty$, simple ramification (profile $(2, 1^{d-2})$) over each $q_j$, and unramified elsewhere; $T_d \subset S_d$ is the set of transpositions and $C_\mu \subset S_d$ is the conjugacy class of cycle type $\mu$. Labeling the $n$ preimages over $\infty$ multiplies by $|\operatorname{Aut}(\mu)|$: $H_{g;\mu}^{\mathrm{lab}} := |\operatorname{Aut}(\mu)| \, h_{g;\mu}$. Dropping the connectedness (transitivity) requirement defines the **disconnected simple Hurwitz number** $h^\bullet_{r;\mu}$.

2. **Double Hurwitz numbers**: given two partitions $\mu, \nu \vdash d$ and $r := 2g - 2 + \ell(\mu) + \ell(\nu) \ge 0$, the **connected double Hurwitz number** $H_g(\mu, \nu)$ counts automorphism-weighted connected degree-$d$ covers of $\mathbb{P}^1$ of genus $g$ with profile $\mu$ over $0$, profile $\nu$ over $\infty$, and simple ramification over $r$ fixed points in $\mathbb{P}^1 \setminus \{0, \infty\}$ (equivalently $\frac{1}{d!}$ times the count of transitive tuples $(\sigma, \tau_1, \dots, \tau_r) \in C_\mu \times T_d^r$ with $\sigma \tau_1 \cdots \tau_r \in C_\nu$); labeling the preimages over $0$ and $\infty$ gives $H_g^{\mathrm{lab}}(\mu, \nu) = |\operatorname{Aut}(\mu)|\,|\operatorname{Aut}(\nu)|\, H_g(\mu, \nu)$, and dropping transitivity gives $H^\bullet_r(\mu, \nu)$.

Geometrically, for fixed $(g, \mu)$ with $r > 0$, the Hurwitz stack $\mathcal{H}_{g;\mu}$ of connected simple branched covers is a smooth $r$-dimensional Deligne–Mumford stack whose étale branch morphism $\mathrm{br} \colon \mathcal{H}_{g;\mu} \to \operatorname{Conf}_r(\mathbb{A}^1)$ has stack degree $H_{g;\mu}^{\mathrm{lab}}$ (for $g = 0, \mu = (d)$, the Lyashko–Looijenga morphism on monic centered degree-$d$ polynomials has degree $d^{d-2} = d \cdot h_{0;(d)}$, where the factor $d$ accounts for the cyclic rotation symmetry $z \mapsto \zeta_d z$).

## Depends on

- [Genus of a compact Riemann surface](../../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/genus.md)
- [Branch Model](../../../../enumerative-geometry/stable-maps-and-quasimaps/hurwitz-branch-models/branch-model.md)

## Proof depends on

- [Genus of a compact Riemann surface](../../../jacobians-and-compactified-jacobians/jacobians-of-compact-riemann-surfaces/genus.md)
- [Branch Model](../../../../enumerative-geometry/stable-maps-and-quasimaps/hurwitz-branch-models/branch-model.md)

## Sources

- A. Hurwitz, *Ueber Riemann'sche Flächen mit gegebenen Verzweigungspunkten*, Math. Ann. 39 (1891), §1–§4, pp. 1–60, [https://doi.org/10.1007/BF01199469](https://doi.org/10.1007/BF01199469).
- W. Fulton, *Hurwitz schemes and irreducibility of moduli of algebraic curves*, Ann. of Math. (2) 90 (1969), §1–§4, pp. 542–575, [https://doi.org/10.2307/1970748](https://doi.org/10.2307/1970748).
- A. Okounkov, *Toda equations for Hurwitz numbers*, Math. Res. Lett. 7 (2000), §1, pp. 447–453, [https://doi.org/10.4310/MRL.2000.v7.n4.a10](https://doi.org/10.4310/MRL.2000.v7.n4.a10).
- R. Cavalieri and E. Miles, *Riemann Surfaces and Algebraic Curves: A First Course in Hurwitz Theory*, LMS Student Texts 87, Cambridge University Press, 2016, Chapter 5–7, pp. 69–110, [https://doi.org/10.1017/CBO9781316569252](https://doi.org/10.1017/CBO9781316569252).
