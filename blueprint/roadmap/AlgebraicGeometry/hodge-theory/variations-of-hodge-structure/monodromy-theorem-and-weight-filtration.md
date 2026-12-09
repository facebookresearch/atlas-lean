# Monodromy theorem and monodromy weight filtration

For a polarized variation of integral Hodge structure of weight $k$ over the punctured disk $\Delta^*$, the monodromy operator $T$ is quasi-unipotent with $(T^m - I)^{k+1} = 0$ for some $m \ge 1$, and its nilpotent logarithm $N = \log(T_u)$ determines a unique monodromy weight filtration $W_\bullet(N)$ centered at $k$.

Let $(\mathbb{V}_{\mathbb{Z}}, \mathcal{F}^\bullet, Q)$ be a polarized variation of integral Hodge structure of weight $k \ge 0$ (with Hodge types in $[0, k]$) over the punctured unit disk $\Delta^* = \{q \in \mathbb{C} : 0 < |q| < 1\}$, and let $T \in G_{\mathbb{Z}} = \operatorname{Aut}(H_{\mathbb{Z}}, Q)$ be the monodromy transformation around the positively oriented generator of $\pi_1(\Delta^*)$.

1. **Quasi-unipotency and index of unipotency (Borel; Landman; Griffiths; Schmid).** Every eigenvalue of $T$ is a root of unity: there exists a positive integer $m \ge 1$ such that $T^m$ is unipotent, and in fact

$$(T^m - I)^{k+1} = 0.$$

Decomposing $T = T_s T_u = T_u T_s$ into commuting semisimple (finite-order) and unipotent parts over $\mathbb{Q}$, the **monodromy logarithm**

$$N = \log(T_u) = \sum_{j=1}^k \frac{(-1)^{j-1}}{j} (T_u - I)^j \in \mathfrak{g}_{\mathbb{Q}}$$

is a nilpotent endomorphism of $H_{\mathbb{Q}}$ with $N^{k+1} = 0$ and $Q(Nu, v) + Q(u, Nv) = 0$.
2. **Monodromy weight filtration (Deligne).** For any nilpotent endomorphism $N$ of a finite-dimensional vector space $H$ over a field of characteristic $0$ with $N^{k+1} = 0$, there exists a unique increasing filtration $0 = W_{-1} \subseteq W_0 \subseteq \cdots \subseteq W_{2k} = H$ centered at $k$ such that:
   - $N(W_j) \subseteq W_{j-2}$ for all $j \in \mathbb{Z}$;
   - for every integer $r \ge 0$, the iterated power $N^r$ induces an isomorphism

$$N^r : \mathrm{Gr}^W_{k+r} H \xrightarrow{\;\sim\;} \mathrm{Gr}^W_{k-r} H.$$

## Depends on

- [Polarized variation of Hodge structure](variation-of-hodge-structure.md)
- [Period map and Griffiths infinitesimal period relation](period-map-and-infinitesimal-period-relation.md)
- [Limiting Hodge Data](../../../Geometry/not-yet-classified/limiting-hodge-structures/limiting-hodge-data.md)

## Proof depends on

- [Polarized variation of Hodge structure](variation-of-hodge-structure.md)
- [Period map and Griffiths infinitesimal period relation](period-map-and-infinitesimal-period-relation.md)
- [Limiting Hodge Data](../../../Geometry/not-yet-classified/limiting-hodge-structures/limiting-hodge-data.md)

## Sources

- W. Schmid, *Variation of Hodge structure: the singularities of the period mapping*, [Invent. Math. 22 (1973), 211–319](https://doi.org/10.1007/BF01389674), §4 and §6, Theorem 4.5, Lemma 6.4, and Theorem 6.1.
- P. Deligne, *La conjecture de Weil, II*, [Publ. Math. IHÉS 52 (1980), 137–252](https://doi.org/10.1007/BF02684780), §1.6, Proposition 1.6.1.
- J. Carlson, S. Müller-Stach, and C. Peters, [*Period Mappings and Period Domains*](https://doi.org/10.1017/9781316995846), 2nd ed., Cambridge University Press, 2017, §11.1, Lemma 11.1.2 and Theorem 11.1.3.
