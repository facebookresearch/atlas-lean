# Least-squares estimation of microvascular network flows from incomplete boundary data

This page defines a method that assigns flows to every segment of a microvascular network when flow or pressure is known
at a specified subset of its boundary nodes, possibly all of them. The network is a finite connected graph with a set $N$ of nodes and a set $S$ of
segments, no segment joining a node to itself; each segment $j$ has a positive flow direction from its start node to its
end node, a radius $r_j > 0$, a length $\ell_j > 0$ and an effective viscosity $\mu_j > 0$ (the finiteness, connectedness,
absence of self-loops and positivity are page restrictions). Connectedness means connectedness of the underlying undirected graph and includes a nonempty node set; segments are independently indexed, allowing parallel segments. By Poiseuille's law the segment flows are linear in the node pressures $p_k$,

$$Q_j = \sum_{k \in N} M_{jk} \, p_k, \qquad M_{jk} = \begin{cases} +\pi r_j^4 / (8 \mu_j \ell_j) & \text{if } k \text{ is the start node of } j, \\ -\pi r_j^4 / (8 \mu_j \ell_j) & \text{if } k \text{ is the end node of } j, \\ 0 & \text{otherwise.} \end{cases}$$

With $L_{ij} = -1$ if node $i$ is the start node of segment $j$, $+1$ if it is the end node and $0$ otherwise, conservation of
mass reads $\sum_{j \in S} L_{ij} Q_j + Q_{0i} = 0$, where $Q_{0i}$ is the inflow at a boundary node $i$ (an outflow if
negative) and $Q_{0i} = 0$ at interior nodes. With $K_{ik} = \sum_{j \in S} L_{ij} M_{jk}$ this gives
$\sum_k K_{ik} p_k = -Q_{0i}$. A pressure condition at node $i$ replaces the $i$-th row by a single diagonal entry $1$ and the
right side by the prescribed pressure; write $\tilde K$ and $b$ for the matrix and right side after all such replacements
(the source writes $K$ and $-Q_{0i}$ for both).

**Incomplete data.** Let $I$ be the set of interior nodes and $B$ the set of boundary nodes with known conditions. Boundary nodes are $N \setminus I$, so $I \cap B = \varnothing$. The prescribed-pressure nodes form a subset $P \subseteq B$; nodes in $B \setminus P$ have prescribed inflow. Boundary nodes outside $B$ impose no constraint. The
constraints

$$\sum_{k \in N} \tilde K_{ik} \, p_k = b_i, \qquad i \in I \cup B,$$

are assumed feasible. Choose a target pressure $p_{0k}$ at each node, a target wall shear stress
$\tau_{0j}$ in each segment, including its sign, and weighting factors $k_p > 0$ and $k_\tau \ge 0$ (a page restriction), and let $w_k = \frac{1}{2} \sum \ell_j$, the
sum running over the segments $j$ meeting node $k$. The wall shear stress of segment $j$ is taken proportional to its flow,
$\tau_j = c_j Q_j$ with $c_j = 4 \mu / (\pi r_j^3)$ held fixed during the optimization; the viscosity $\mu$ in $c_j$ is written without a segment index, as in the source. It is supplied as a fixed real parameter separately from the segment effective viscosities $\mu_j$. A **least-squares flow estimate** is a choice of node
pressures that minimizes the weighted squared deviation from the targets (a minimizer; this page does not claim that it is
unique),

$$\mathcal{D} = \frac{1}{2} k_p \sum_{k \in N} w_k \, (p_k - p_{0k})^2 + \frac{1}{2} k_\tau \sum_{j \in S} \ell_j \, (\tau_j - \tau_{0j})^2,$$

subject to the constraints.

## Expansion

Statement prerequisites:

- [Vessel resistance under Poiseuille's law scales as the inverse fourth power of the radius](../../vessel-resistance-under-poiseuille-s-law.md), for the Poiseuille conductance of a segment

## Sources

- B. C. Fry, J. Lee, N. P. Smith and T. W. Secomb, "Estimation of blood flow rates in large microvascular networks",
  *Microcirculation* 19(6) (2012), 530–538, <https://doi.org/10.1111/j.1549-8719.2012.00184.x>: Methods, "Network
  hemodynamics", Eqs. (1)–(6) and the caption of Fig. 1, and "Estimation of flows with incomplete boundary conditions", Eqs. (7)–(12); "Target
  pressures and shear stresses" for the iteration on signs and weights; accepted author manuscript in PubMed Central
  (<https://pmc.ncbi.nlm.nih.gov/articles/PMC3407827/>), whose section and equation numbers these are.
