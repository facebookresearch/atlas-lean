# Concentration and resampling stability of bounded-depth local quantum circuits

The output distribution of a bounded-depth QAOA or local quantum circuit concentrates sharply around its expected energy and exhibits Lipschitz stability in average overlap under interpolation or resampling of the random disorder.

Let $G_N$ be a sparse random $D$-regular graph or hypergraph on $N$ vertices (or a dense Gaussian $q$-spin Hamiltonian $H_{N, q}$), and let $|\psi_p(H)\rangle$ be the output state of a depth-$p$ QAOA (or $p$-local quantum circuit) with fixed angles or bounded gate depth.

1. (Energy concentration) For any constant depth $p \ge 1$ (and up to $p \le c \log N$ on sparse graphs with bounded degree $D$, where light cones have size $o(N)$), the measured energy $H(Z) / N$ for $Z \sim |\langle z | \psi_p(H) \rangle|^2$ concentrates around its mean $\frac{1}{N} \langle \psi_p(H) | H | \psi_p(H) \rangle$ with variance vanishing as $N \to \infty$ (and sub-exponential tail bounds for low-degree local quantum states via polynomial approximations).
2. (Disorder-interpolation stability) Along a single-edge resampling sequence $G^{(0)}, G^{(1)}, \dots, G^{(M)}$ connecting two independent sparse graphs of bounded degree $D$ (with light-cone size at most $L_p = O(D^p)$), resampling a single edge alters at most $2 L_p$ vertex marginals, yielding the explicit step bound

$$
\Bigl|\mathbb{E}\bigl[R(Z^{(0)}, Z^{(s+1)})\bigr] - \mathbb{E}\bigl[R(Z^{(0)}, Z^{(s)})\bigr]\Bigr| \le \frac{4 L_p}{N} = O\!\left(\frac{D^p}{N}\right)
$$

for every $0 \le s < M$; analogously, along the dense Gaussian interpolation $H^{(t)} = \sqrt{1 - t^2} H^{(0)} + t H^{(1)}$, $t \mapsto \mathbb{E}[R(Z^{(0)}, Z^{(t)})]$ varies continuously from $0$ (at $t = 1$) to the self-overlap (at $t = 0$).

## Proof sketch

On bounded-degree graphs, two edges whose radius-$p$ light cones are disjoint have independent measurement outcomes in $|\psi_p\rangle$, bounding $\operatorname{Var}(C/N) \le O(D^{2p}/N)$; Anshu–Metger upgrade this to exponential concentration via Chebyshev polynomial approximations of step functions combined with locality. Along an edge-by-edge resampling path, changing one clause alters only spins whose radius-$p$ light cone contains an endpoint of that edge (at most $2 L_p$ vertices, each shifting $R$ by at most $2/N$), giving the $4 L_p / N$ stability bound.

## Depends on

- [Light-cone locality theorem for depth-p QAOA](qaoa-light-cone-locality-theorem.md)
- [Infinite-size QAOA performance on pure p-spin and large-girth MaxCut models](qaoa-p-spin-large-n-energy-limit.md)

## Proof depends on

- [Light-cone locality theorem for depth-p QAOA](qaoa-light-cone-locality-theorem.md)
- [Infinite-size QAOA performance on pure p-spin and large-girth MaxCut models](qaoa-p-spin-large-n-energy-limit.md)

## Sources

- A. Anshu and T. Metger, *Concentration bounds for quantum states and limitations on the QAOA from polynomial approximations*, in 14th Innovations in Theoretical Computer Science Conference (ITCS 2023), LIPIcs 251 (2023), 5:1–5:20, and Quantum 7 (2023), 999, Theorems 1–2, [DOI:10.22331/q-2023-05-11-999](https://doi.org/10.22331/q-2023-05-11-999).
- J. Basso, D. Gamarnik, S. Mei, and L. Zhou, *Performance and limitations of the QAOA at constant levels on large sparse hypergraphs and spin glass models*, FOCS 2022, 335–343, §3, [DOI:10.1109/FOCS54457.2022.00039](https://doi.org/10.1109/FOCS54457.2022.00039).
