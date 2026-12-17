# Jain: polynomial-time equilibria of linear Arrow–Debreu markets via a convex program

Equilibria of an Arrow–Debreu exchange market with linear utilities are described by an explicit convex feasibility program in allocations and logarithms of prices, and Jain computes an exact equilibrium in polynomial time with the ellipsoid method and simultaneous Diophantine approximation.

**Theorem (Jain, 2007).** Consider an exchange market with linear utilities and rational data. In the *bijective* form to which general linear markets reduce, by giving each owned good its own name and splitting an agent who owns several goods into copies with the same utility, there are agents $A$, agent $i$ owns one unit of good $i$, and agent $i$ has utility $\sum_k u_{ik} x_{ik}$ with $u_{ik} \in \mathbb Q_{\ge 0}$; let $E = \{(i, k) : u_{ik} > 0\}$, and assume that every agent has at least one good of positive utility (an agent with zero utility for every good could not spend its income on goods it values, and such markets are excluded here). An *equilibrium* consists of prices $p_i > 0$ and allocations $x_{ik} \ge 0$ such that every good is fully sold, every agent spends exactly its income $p_i$, and an agent buys good $k$ only if $u_{ik} / p_k$ is maximal among all goods. With $q_i = \log p_i$, consider the convex feasibility program in variables $x = (x_{ik})_{(i,k) \in E} \ge 0$, one variable for each pair of positive utility (all other allocations are fixed to zero, as in Jain's program), and $q \in \mathbb R^{A}$:

$$
q_i - q_j \le \log \Bigl( \sum_{k : (i,k) \in E} u_{ik} x_{ik} \Bigr) - \log u_{ij} \quad ((i, j) \in E), \qquad \sum_{j : (j,i) \in E} x_{ji} = 1 \quad (i \in A).
$$

Each constraint of the first kind is convex because the logarithm of a nonnegative linear form is concave, and it imposes the bang-per-buck condition $u_{ij} / p_j \le (\sum_k u_{ik} x_{ik}) / p_i$ only for pairs with $u_{ij} > 0$. Jain's results are: (i) when the market has an equilibrium, the feasible solutions of this program are exactly the equilibria, with $p_i = e^{q_i}$; (ii) the set of equilibrium allocations is convex and the equilibrium prices are log-convex; and (iii) for markets that have an equilibrium, there is an algorithm that computes an exact equilibrium in time polynomial in the input size, by solving the program with the ellipsoid method and rounding by simultaneous Diophantine approximation.

## Expansion

At an equilibrium, agent $i$ spends its whole income $p_i$ on goods of maximum bang-per-buck $\beta_i = \max_k u_{ik} / p_k$, so its utility equals $\beta_i p_i$; the first family of constraints says $u_{ij} / p_j \le \beta_i$ for every $j$ with $u_{ij} > 0$, after taking logarithms, and the second says that each good is fully allocated. Conversely, at a feasible point (where $x$ is supported on $E$ by the choice of variables), multiplying the constraint for $(i, j)$ by $x_{ij}$ and summing over $j$ shows that agent $i$ spends at least its income $p_i$; summing over agents and using the clearing equations shows that all these inequalities are equalities, so every agent spends exactly its income and buys only goods of maximum bang-per-buck. Exact computation needs more than solving the program approximately: Jain strengthens a theorem of Grötschel, Lovász and Schrijver on the ellipsoid method (allowing ellipsoids that contain only part of the feasible region) and uses simultaneous Diophantine approximation to recover an exact rational solution from a sufficiently precise approximate one. Existence of an equilibrium in linear markets is characterized by Gale's condition that no set of agents is super self-sufficient; in the bijective form, Gale's earlier sufficient condition of irreducibility is equivalent to strong connectivity of the graph $(A, E)$.

Key unstated prerequisites needed before this node is ready for formalization:

- The reduction of general linear exchange markets to the bijective form, and the equilibrium conditions above.
- Gale's necessary and sufficient condition for the existence of an equilibrium in linear exchange markets.
- The ellipsoid method for convex feasibility, Jain's extension of the Grötschel–Lovász–Schrijver theorem, and simultaneous Diophantine approximation for exact rational recovery.
- The equivalence between feasible points of the program and equilibria.

## Depends on

- [Arrow–Debreu exchange market and competitive equilibrium](../exchange-economies/arrow-debreu-exchange-market-and-competitive-equilibrium.md)

## Proof depends on

- [Arrow–Debreu exchange market and competitive equilibrium](../exchange-economies/arrow-debreu-exchange-market-and-competitive-equilibrium.md)

## Sources

- Kamal Jain, "A polynomial time algorithm for computing an Arrow–Debreu market equilibrium for linear utilities", *SIAM Journal on Computing* 37(1), 2007, 303–318, [https://doi.org/10.1137/S0097539705447384](https://doi.org/10.1137/S0097539705447384) (main results, stated in the abstract: the exact polynomial-time algorithm via the ellipsoid method and simultaneous Diophantine approximation, convexity of equilibrium allocations and log-convexity of equilibrium prices, and the extension of the Grötschel–Lovász–Schrijver theorem).
- Nikhil R. Devanur, Jugal Garg and László A. Végh, "A rational convex program for linear Arrow–Debreu markets", *ACM Transactions on Economics and Computation* 5(1), 2016, Article 6, [https://doi.org/10.1145/2930658](https://doi.org/10.1145/2930658) (Section 3.1 for the bijective form, the reduction of general markets to it following Jain, Gale's existence conditions and Lemma 17; Section 3.2 for the program (CP-J), identified as the convex program of Nenakov and Primak and of Jain, and the remark that if an equilibrium exists then every feasible solution of that program is one).
