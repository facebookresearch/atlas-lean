# Recurrent sandpile configurations and critical group

On a finite connected graph $G = (V, E)$ with sink $s \in V$, a stable sandpile configuration $c$ is **recurrent** if it is reachable from every stable configuration by adding nonnegative chips and stabilizing. Endowed with stabilized addition $c_1 \oplus c_2 = \operatorname{stab}(c_1 + c_2)$, the set of recurrent configurations forms a finite abelian group $K(G, s)$, the **sandpile (critical) group**.

## Definition

Let $G = (V, E)$ be a finite connected undirected simple graph with $|V| \ge 2$ and sink $s \in V$, and set $\tilde{V} = V \setminus \{s\}$. Denote by $\Omega_{\mathrm{stab}}$ the finite set of stable configurations $c : \tilde{V} \to \mathbb{Z}_{\ge 0}$ with $0 \le c(v) < \deg_G(v)$ for all $v \in \tilde{V}$, and define the commutative associative binary operation $\oplus$ on $\Omega_{\mathrm{stab}}$ by

$$
c_1 \oplus c_2 = \operatorname{stab}(c_1 + c_2).
$$

1. A stable configuration $c \in \Omega_{\mathrm{stab}}$ is **recurrent** (or **critical**) if for every $a \in \Omega_{\mathrm{stab}}$ there exists $b : \tilde{V} \to \mathbb{Z}_{\ge 0}$ such that $c = \operatorname{stab}(a + b)$ (equivalently, $c$ is a recurrent state of the finite Markov chain on $\Omega_{\mathrm{stab}}$ that at each step adds $1$ chip to a uniformly chosen vertex $v \in \tilde{V}$ and stabilizes).
2. The **sink-firing chip vector** $\beta_s : \tilde{V} \to \{0, 1\}$ is defined by $\beta_s = \Delta_s \mathbf{1}_{\tilde{V}}$ (so $\beta_s(v) = \mathbf{1}_{\{v, s\} \in E}$), representing the chips transferred into $\tilde{V}$ by firing the sink $s$ once.

3. The set $\mathcal{R}(G, s) \subseteq \Omega_{\mathrm{stab}}$ of recurrent configurations equipped with $\oplus$ is the **sandpile group** (or **critical group**) $K(G, s) = (\mathcal{R}(G, s), \oplus)$.

## Depends on

- [Abelian confluence and odometer invariance of sandpile stabilization](sandpile-abelian-confluence-and-odometer.md)

## Proof depends on

None.

## Sources

- D. Dhar, ["Self-organized critical state of sandpile automaton models"](https://doi.org/10.1103/PhysRevLett.64.1613), *Physical Review Letters* 64 (1990), no. 14, 1613–1616.
- N. L. Biggs, ["Chip-firing and the critical group of a graph"](https://doi.org/10.1023/A:1018611014097), *Journal of Algebraic Combinatorics* 9 (1999), no. 1, 25–45, Section 3.
- C. J. Klivans, [*The Mathematics of Chip-Firing*](https://doi.org/10.1201/9781315206899), CRC Press, 2018, Chapter 4, Sections 4.1–4.2.
