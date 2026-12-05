# Avalanche Green-function identity for the stationary Abelian sandpile

On a finite connected graph $G = (V, E)$ with sink $s \in V$, the uniform distribution on the recurrent set $\mathcal{R}(G, s)$ is the unique stationary measure of the driven sandpile chain. Adding one grain at a vertex $u \ne s$ and stabilizing produces an expected number of topplings at $v \ne s$ equal to the discrete Green's function $(\Delta_s^{-1})_{uv}$.

## Statement

Let $G = (V, E)$ be a finite connected undirected simple graph with $|V| \ge 2$, sink $s \in V$, non-sink vertex set $\tilde{V} = V \setminus \{s\}$, and reduced Laplacian $\Delta_s$.

1. (**Uniform stationary measure.**) In the discrete-time Markov chain on $\mathcal{R}(G, s)$ that at each step picks a vertex $u \in \tilde{V}$ with positive probability $p_u > 0$ ($\sum_{u \in \tilde{V}} p_u = 1$) and transitions $c \mapsto c \oplus e_u = \operatorname{stab}(c + e_u)$, the uniform distribution $\mu_{\mathrm{unif}}$ on $\mathcal{R}(G, s)$ (assigning mass $1 / \tau(G)$ to each recurrent configuration) is the unique stationary distribution.
2. (**Dhar's Green-function identity.**) Let $C \sim \mu_{\mathrm{unif}}$ be uniformly distributed on $\mathcal{R}(G, s)$, fix any $a \in \tilde{V}$, and let $\mathbf{n}(C, a) \in \mathbb{Z}_{\ge 0}^{\tilde{V}}$ be the odometer vector of stabilizing $C + e_a$. Then for every $v \in \tilde{V}$,

    $$
    \mathbb{E}\bigl[n_v(C, a)\bigr] = (\Delta_s^{-1})_{va} = (\Delta_s^{-1})_{av}.
    $$

In particular, the expected total number of topplings in an avalanche triggered at $a$ equals $\sum_{v \in \tilde{V}} (\Delta_s^{-1})_{av}$.

## Proof idea

Because $(\mathcal{R}(G, s), \oplus)$ is a finite abelian group, each translation $c \mapsto c \oplus e_u$ is a bijection on $\mathcal{R}(G, s)$, so the transition matrix $P$ is doubly stochastic and preserves $\mu_{\mathrm{unif}}$; since the cosets of $\{e_a : a \in \tilde{V}\}$ generate the sandpile group $K(G, s)$ and $p_a > 0$ for all $a$, the chain is irreducible, making $\mu_{\mathrm{unif}}$ unique. For the Green-function identity, stabilization gives $C \oplus e_a = C + e_a - \Delta_s \mathbf{n}(C, a)$ pointwise. Because $C \oplus e_a$ has the same uniform law on $\mathcal{R}(G, s)$ as $C$, taking expectations yields $\Delta_s \mathbb{E}[\mathbf{n}(C, a)] = e_a$. Multiplying by the symmetric matrix $\Delta_s^{-1}$ gives $\mathbb{E}[n_v(C, a)] = (\Delta_s^{-1})_{va} = (\Delta_s^{-1})_{av}$.

## Depends on

- [Sandpile group isomorphism and Kirchhoff spanning-tree order](sandpile-group-isomorphism-and-kirchhoff-order.md)
- [Abelian confluence and odometer invariance of sandpile stabilization](sandpile-abelian-confluence-and-odometer.md)

## Proof depends on

- [Sandpile group isomorphism and Kirchhoff spanning-tree order](sandpile-group-isomorphism-and-kirchhoff-order.md)
- [Abelian confluence and odometer invariance of sandpile stabilization](sandpile-abelian-confluence-and-odometer.md)
- [Finite termination of legal sandpile topplings](sandpile-finite-termination.md)

## Sources

- D. Dhar, ["Self-organized critical state of sandpile automaton models"](https://doi.org/10.1103/PhysRevLett.64.1613), *Physical Review Letters* 64 (1990), no. 14, 1613–1616, Equations (12)–(14).
- D. Dhar, ["Theoretical studies of self-organized criticality"](https://doi.org/10.1016/j.physa.2006.04.004), *Physica A* 369 (2006), no. 1, 29–70, Section 4.1.
