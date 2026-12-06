# Avalanche Green-function identity for the stationary Abelian sandpile

On a finite connected graph with sink $s$, adding one grain at a vertex $a \ne s$ to a uniformly random recurrent configuration and stabilizing produces an expected number of topplings at $v \ne s$ equal to the discrete Green's function $(\Delta_s^{-1})_{va}$.

## Statement

Let $G = (V, E)$ be a finite connected undirected simple graph with $|V| \ge 2$, sink $s \in V$, non-sink vertex set $\tilde{V} = V \setminus \{s\}$, and reduced Laplacian $\Delta_s$. Let $C$ be uniformly distributed on $\mathcal{R}(G, s)$, fix any $a \in \tilde{V}$, and let $\mathbf{n}(C, a) \in \mathbb{Z}_{\ge 0}^{\tilde{V}}$ be the odometer vector of stabilizing $C + e_a$. Then for every $v \in \tilde{V}$,

$$
\mathbb{E}\bigl[n_v(C, a)\bigr] = (\Delta_s^{-1})_{va} = (\Delta_s^{-1})_{av}.
$$

## Remarks

In particular, the expected total number of topplings in an avalanche triggered at $a$ equals $\sum_{v \in \tilde{V}} (\Delta_s^{-1})_{av}$.

## Proof idea

Stabilization gives $C \oplus e_a = C + e_a - \Delta_s \mathbf{n}(C, a)$ pointwise. By the [uniform stationary measure](sandpile-uniform-stationary-measure.md), $C \oplus e_a$ has the same uniform law on $\mathcal{R}(G, s)$ as $C$, taking expectations yields $\Delta_s \mathbb{E}[\mathbf{n}(C, a)] = e_a$. Multiplying by the symmetric matrix $\Delta_s^{-1}$ gives $\mathbb{E}[n_v(C, a)] = (\Delta_s^{-1})_{va} = (\Delta_s^{-1})_{av}$.

## Depends on

- [Recurrent sandpile configurations and critical group](recurrent-sandpile-configurations-and-critical-group.md)
- [Abelian confluence and odometer invariance of sandpile stabilization](sandpile-abelian-confluence-and-odometer.md)

## Proof depends on

- [Uniform stationary measure of the driven sandpile](sandpile-uniform-stationary-measure.md)
- [Abelian confluence and odometer invariance of sandpile stabilization](sandpile-abelian-confluence-and-odometer.md)
- [Finite termination of legal sandpile topplings](sandpile-finite-termination.md)

## Sources

- D. Dhar, ["Self-organized critical state of sandpile automaton models"](https://doi.org/10.1103/PhysRevLett.64.1613), *Physical Review Letters* 64 (1990), no. 14, 1613–1616, Equations (12)–(14).
- D. Dhar, ["Theoretical studies of self-organized criticality"](https://doi.org/10.1016/j.physa.2006.04.004), *Physica A* 369 (2006), no. 1, 29–70, Section 4.1.
