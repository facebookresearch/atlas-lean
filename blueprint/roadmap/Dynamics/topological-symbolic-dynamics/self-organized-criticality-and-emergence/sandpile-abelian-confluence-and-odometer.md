# Abelian confluence and odometer invariance of sandpile stabilization

On a finite connected undirected simple graph $G = (V, E)$ with sink $s \in V$, every nonnegative chip configuration $c$ stabilizes to a unique stable configuration $\operatorname{stab}(c)$ independent of the order in which unstable vertices are toppled, and every vertex topples the exact same number of times $u(v)$ in every terminating legal sequence.

## Statement

Let $G = (V, E)$ be a finite connected undirected simple graph with $|V| \ge 2$, sink $s \in V$, non-sink vertex set $\tilde{V} = V \setminus \{s\}$, and reduced Laplacian $\Delta_s$. For any nonnegative configuration $c : \tilde{V} \to \mathbb{Z}_{\ge 0}$, let $(v_1, \dots, v_k)$ and $(w_1, \dots, w_\ell)$ be two legal toppling sequences from $c$ that terminate in stable configurations $c'$ and $c''$, respectively, with toppling-count (odometer) vectors $u, u' \in \mathbb{Z}_{\ge 0}^{\tilde{V}}$ ($u(v) = |\{r : v_r = v\}|$). Then:

1. (**Uniqueness of stabilization and odometer.**) $c' = c''$, $u = u'$, and $k = \ell$, with

    $$
    \operatorname{stab}(c) = c - \Delta_s u.
    $$

2. (**Least-action characterization of the odometer.**) The odometer $u$ is the coordinatewise minimum vector in $\mathbb{Z}_{\ge 0}^{\tilde{V}}$ satisfying $c - \Delta_s w < \deg_G$ on $\tilde{V}$ (equivalently, among all $w \in \mathbb{Z}_{\ge 0}^{\tilde{V}}$ for which $c - \Delta_s w$ is stable, since $c - \Delta_s u \ge 0$ automatically).
3. (**Abelian commutativity of chip addition and stabilization.**) For all nonnegative configurations $c_1, c_2$,

    $$
    \operatorname{stab}\bigl(\operatorname{stab}(c_1) + c_2\bigr) = \operatorname{stab}(c_1 + c_2).
    $$

## Proof idea

First establish local confluence (the diamond property): if two distinct vertices $x \ne y$ are both unstable in $c$, then toppling $x$ adds $\mathbf{1}_{\{x, y\} \in E} \ge 0$ chips to $y$, leaving $y$ unstable; hence both orders $(x, y)$ and $(y, x)$ are legal and produce the identical configuration $c - \Delta_s e_x - \Delta_s e_y$ with the same toppling counts. Combining local confluence with finite termination via Newman's lemma (induction on the potential $\Phi(c) = \mathbf{1}^\top \Delta_s^{-1} c$) yields uniqueness of both $\operatorname{stab}(c)$ and the odometer $u$. For the least-action property, if $w \in \mathbb{Z}_{\ge 0}^{\tilde{V}}$ satisfies $c - \Delta_s w < \deg_G$ on $\tilde{V}$, induction along the legal sequence $(v_1, \dots, v_k)$ proves $u_r \le w$ at every step $r$ (at the first step where $v_r$ would exceed $w(v_r)$, $w(v_r) = u_{r-1}(v_r)$ and $w(y) \ge u_{r-1}(y)$ for $y \ne v_r$ would force $(c - \Delta_s w)(v_r) \ge c_{r-1}(v_r) \ge \deg_G(v_r)$, a contradiction). Finally, any legal sequence for $c_1$ remains legal for $c_1 + c_2$ because $c_2 \ge 0$, so Abelian commutativity follows from uniqueness of stabilization.

## Depends on

- [Abelian sandpile model on a finite graph with sink](abelian-sandpile-model-on-a-finite-graph.md)
- [Finite termination of legal sandpile topplings](sandpile-finite-termination.md)

## Proof depends on

- [Abelian sandpile model on a finite graph with sink](abelian-sandpile-model-on-a-finite-graph.md)
- [Finite termination of legal sandpile topplings](sandpile-finite-termination.md)

## Sources

- D. Dhar, ["Self-organized critical state of sandpile automaton models"](https://doi.org/10.1103/PhysRevLett.64.1613), *Physical Review Letters* 64 (1990), no. 14, 1613–1616.
- A. Björner, L. Lovász, and P. W. Shor, ["Chip-firing games on graphs"](https://doi.org/10.1016/S0195-6698(13)80011-X), *European Journal of Combinatorics* 12 (1991), no. 4, 283–291, Lemma 2.1.
- C. J. Klivans, [*The Mathematics of Chip-Firing*](https://doi.org/10.1201/9781315206899), CRC Press, 2018, Chapter 2, Theorem 2.2.2 and Section 2.6 (least action principle).
