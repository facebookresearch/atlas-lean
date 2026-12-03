# Compatibility of the tame character in towers

Let $L \supseteq M \supseteq K$ be complete discretely valued fields whose residue fields are perfect of
characteristic $p > 0$, with $L/K$ and $M/K$ finite Galois, $G = \operatorname{Gal}(L/K)$ and
$G' = \operatorname{Gal}(M/K)$ with ramification groups $G_i$ and $G'_i$, $L_0 = L^{G_0}$, $L_1 = L^{G_1}$,
$M_0 = M^{G'_0}$ and $M_1 = M^{G'_1}$, and let $N = (G_0 : G_1) = [L_1 : L_0]$ and $N' = (G'_0 : G'_1) = [M_1 : M_0]$ be
the prime-to-$p$ parts of the ramification indices $e(L/K)$ and $e(M/K)$. Then $M_0 \subseteq L_0$ and
$M_1 \subseteq L_1$, $N'$ divides $N$, restriction maps $\operatorname{Gal}(L_1/L_0)$ into $\operatorname{Gal}(M_1/M_0)$,
and the square

$$\begin{array}{ccc}
\operatorname{Gal}(L_1/L_0) & \xrightarrow{\ \kappa_L\ } & \mu_N(k_L) \\
\downarrow{\scriptstyle \mathrm{res}} & & \downarrow{\scriptstyle \varepsilon \mapsto \varepsilon^{N/N'}} \\
\operatorname{Gal}(M_1/M_0) & \xrightarrow{\ \kappa_M\ } & \mu_{N'}(k_M)
\end{array}$$

commutes, where the rows are the Kummer isomorphisms of
[The tame inertia quotient through Kummer theory](tame-inertia-through-kummer-theory.md) for $L$ and for $M$: the
embeddings $\theta_0$ of the tame extensions $L_1/K$ and $M_1/K$, whose inertia groups are $\operatorname{Gal}(L_1/L_0)$
and $\operatorname{Gal}(M_1/M_0)$ and whose wild inertia groups are trivial, computed with uniformizers of $L_1$ and
$M_1$.

This corrects the diagram (1.35) of Fontaine–Ouyang, whose rows are the maps $\theta_0$ of $L/K$ and of $M/K$ on
$G_0/G_1$ and $G'_0/G'_1$. With $\theta_0$ defined by (1.34) from uniformizers of $L$ and $M$, a uniformizer of $M$ is
$\pi_L^{e(L/M)}$ times a unit of $\mathcal{O}_L$, so that $\theta_0^{M/K}(s|_M) = \theta_0^{L/K}(s)^{e(L/M)}$ for
$s \in G_0$; the right arrow is then $\varepsilon \mapsto \varepsilon^{e(L/M)}$, which differs from
$\varepsilon \mapsto \varepsilon^{N/N'}$ in general. For example, for $K = \mathbb{Q}_2(\zeta_3)$, $L = K(\pi)$ with
$\pi^6 = 2$, $M = K(\pi^2)$ and $g \colon \pi \mapsto -\zeta_3^2 \pi$, one has $N = N' = 3$ while
$\theta_0^{L/K}(g) = \bar\zeta_3^{2}$ and $\theta_0^{M/K}(g|_M) = \bar\zeta_3$. With the Kummer rows above the same
computation applies to $L_1 \supseteq M_1$, where $e(L_1/M_1) = N/N'$.

## Depends on

- [The tame inertia quotient through Kummer theory](tame-inertia-through-kummer-theory.md), for the Kummer isomorphisms $\kappa_L$ and $\kappa_M$
- [Embeddings of the quotients of the ramification filtration into the unit filtration](../ramification-groups-in-the-lower-numbering/embeddings-of-the-ramification-quotients.md), for the embeddings $\theta_0$ of $L_1/K$ and $M_1/K$

## Proof depends on

- [The tame inertia quotient through Kummer theory](tame-inertia-through-kummer-theory.md), for the Kummer map as the embedding $\theta_0$ of $L_1/L_0$ computed with the uniformizer $\alpha$ of $L_1$, applied to $L$ and to $M$
- [Embeddings of the quotients of the ramification filtration into the unit filtration](../ramification-groups-in-the-lower-numbering/embeddings-of-the-ramification-quotients.md), for $\theta_0$ independent of the uniformizer, so that with $\pi_{M_1} = \pi_{L_1}^{N/N'} u$, $u$ a unit, $\theta_0(\mathrm{res}\, g) = \theta_0(g)^{N/N'}$
- [The inertia and wild inertia fields as maximal subextensions](../ramification-groups-in-the-lower-numbering/inertia-and-wild-inertia-fields.md), for $M_0 \subseteq L_0$ and $M_1 \subseteq L_1$, which give the restriction map and the divisibility $N' \mid N$, with $e(L_1/M_1) = e(L_1/K)/e(M_1/K) = N/N'$

## Sources

- J.-M. Fontaine and Y. Ouyang, *Theory of p-adic Galois Representations*, book draft (PDF of 2022-05-26),
  archived at <http://web.archive.org/web/20261014003209/http://staff.ustc.edu.cn/~yiouyang/galoisrep.pdf>:
  §1.3, p. 21 (the prime-to-$p$ part $e'_{L/K}$ of $e_{L/K}$); §1.3.1, p. 24, the commutative diagram (1.35) for a
  tower $L/M/K$ of finite Galois extensions, with $N = e'_{L/K}$ and $N' = e'_{M/K}$, corrected above as computed from
  the map (1.34) of Proposition 1.64, p. 23.
