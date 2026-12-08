# Dhar's burning algorithm for recurrent sandpiles

On a finite connected graph $G = (V, E)$ with sink $s \in V$, a stable configuration $c$ is recurrent if and only if it contains no nonempty forbidden subconfiguration $U \subseteq V \setminus \{s\}$ satisfying $c(v) < \deg_U(v)$ for every $v \in U$, equivalently if and only if **Dhar's burning algorithm** started at $s$ burns every vertex of $G$.

## Statement

Let $G = (V, E)$ be a finite connected undirected simple graph with $|V| \ge 2$, sink $s \in V$, and $\tilde{V} = V \setminus \{s\}$, and let $c : \tilde{V} \to \mathbb{Z}_{\ge 0}$ be a stable configuration ($0 \le c(v) < \deg_G(v)$ for all $v \in \tilde{V}$).

Define **Dhar's burning sequence** $B_0 \subseteq B_1 \subseteq \cdots \subseteq V$ recursively by $B_0 = \{s\}$ and, putting $U_r = V \setminus B_r$,

$$
B_{r+1} = B_r \cup \bigl\{v \in U_r : c(v) \ge \deg_{U_r}(v)\bigr\} = B_r \cup \bigl\{v \in U_r : c(v) + |N_G(v) \cap B_r| \ge \deg_G(v)\bigr\},
$$

where $\deg_{U_r}(v) = |N_G(v) \cap U_r|$ is the number of unburned neighbors of $v$. Because $V$ is finite, $B_r$ stabilizes at a set $B_\infty = B_R$ for some $R \le |V| - 1$. Then the following four conditions are equivalent:

1. (**Recurrence.**) $c \in \mathcal{R}(G, s)$ (accessible from every stable configuration, equivalently $c = \operatorname{stab}(c_{\max} + b)$ for some $b \ge 0$).
2. (**No forbidden subconfiguration.**) For every nonempty subset $U \subseteq \tilde{V}$, there exists $v \in U$ with $c(v) \ge \deg_U(v)$.
3. (**Complete burning.**) Dhar's burning algorithm burns the entire graph: $B_\infty = V$.
4. (**Sink-firing invariance.**) Firing the sink once stabilizes back to $c$, with every non-sink vertex toppling exactly once: $\operatorname{stab}(c + \beta_s) = c$.

## Proof idea

First, $(2) \iff (3)$: if $B_\infty \ne V$, then $U = V \setminus B_\infty \subseteq \tilde{V}$ is a nonempty forbidden subconfiguration; conversely, if $U \subseteq \tilde{V}$ is forbidden, induction on $r$ shows $B_r \cap U = \varnothing$, so $B_\infty \ne V$. Second, $(3) \iff (4)$: firing $s$ adds $\beta_s(v) = |N_G(v) \cap B_0|$ chips to each $v \in \tilde{V}$, making precisely $B_1 \setminus B_0$ unstable; inductively toppling each newly burned layer once gives a legal terminating sequence with odometer $\mathbf{1}_{B_\infty \setminus \{s\}}$, so

$$
\operatorname{stab}(c + \beta_s) = c + \Delta_s \mathbf{1}_{V \setminus B_\infty}
$$

equals $c$ iff $B_\infty = V$ (using nonsingularity of $\Delta_s$). Third, $(1) \implies (2)$: if $c = \operatorname{stab}(c_{\max} + b)$ ($b \ge 0$) and $U \subseteq \tilde{V}$ is nonempty, let $t(x)$ be the last toppling step of $x$ ($0$ if $x$ never topples) and pick $z \in U$ minimizing $t(x)$. If $t(z) = 0$, connectivity of $G$ gives some $x \in U$ with $t(x) = 0$ having a neighbor outside $U$ (so $c(x) \ge c_{\max}(x) \ge \deg_U(x)$) or a neighbor in $U$ that toppled (giving $c(x) \ge c_{\max}(x) + 1 = \deg_G(x) \ge \deg_U(x)$); if $t(z) > 0$, every $y \in N_G(z) \cap U$ topples after $t(z)$, leaving $c(z) \ge \deg_U(z)$. Finally, $(2) \implies (1)$: given any stable $a \in \Omega_{\mathrm{stab}}$, choose $m \in \mathbb{Z}_{\ge 1}$ with $m \det(\Delta_s)\mathbf{1} \ge a$, set $w = m \operatorname{adj}(\Delta_s)\mathbf{1}$ (nonnegative since $\Delta_s^{-1} \ge 0$), and put $b = c + \Delta_s w - a \ge 0$. By least action, $\operatorname{stab}(a + b) = c + \Delta_s v$ for some $0 \le v \le w$; if $v \ne 0$, then $U = \arg\max_{\tilde{V}} v$ satisfies $(\Delta_s v)(x) \ge \deg_G(x) - \deg_U(x)$ and hence $c(x) < \deg_U(x)$ for all $x \in U$, contradicting $(2)$. Thus $v = 0$ and $\operatorname{stab}(a + b) = c$.

## Depends on

- [Abelian sandpile model on a finite graph with sink](abelian-sandpile-model-on-a-finite-graph.md)
- [Abelian confluence and odometer invariance of sandpile stabilization](sandpile-abelian-confluence-and-odometer.md)
- [Recurrent sandpile configurations and critical group](recurrent-sandpile-configurations-and-critical-group.md)

## Proof depends on

- [Finite termination of legal sandpile topplings](sandpile-finite-termination.md)
- [Abelian confluence and odometer invariance of sandpile stabilization](sandpile-abelian-confluence-and-odometer.md)
- [Recurrent sandpile configurations and critical group](recurrent-sandpile-configurations-and-critical-group.md)

## Sources

- D. Dhar, ["Self-organized critical state of sandpile automaton models"](https://doi.org/10.1103/PhysRevLett.64.1613), *Physical Review Letters* 64 (1990), no. 14, 1613–1616 (burning test).
- S. N. Majumdar and D. Dhar, ["Equivalence between the Abelian sandpile model and the $q \to 0$ limit of the Potts model"](https://doi.org/10.1016/0378-4371(92)90447-X), *Physica A* 185 (1992), no. 1–4, 129–145, Section 2.
- C. J. Klivans, [*The Mathematics of Chip-Firing*](https://doi.org/10.1201/9781315206899), CRC Press, 2018, Chapter 2, Theorem 2.6.24 (Dhar's burning algorithm).
