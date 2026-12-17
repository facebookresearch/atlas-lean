# Traub–Vygen (22+ε)-approximation for ATSP

Traub and Vygen sharpen every step of the Svensson–Tarnawski–Végh constant-factor algorithm for the asymmetric traveling salesman problem, improving the approximation ratio from 506 to $22 + \varepsilon$ for every $\varepsilon > 0$ and the integrality ratio of the standard LP to at most 22.

**Theorem (Traub and Vygen, 2022).** An instance of the *asymmetric traveling salesman problem* (ATSP) is a finite strongly connected directed graph $G = (V, A)$ with $|V| \ge 2$ and arc weights $w \colon A \to \mathbb{R}_{\ge 0}$; a *tour* is a closed directed walk visiting every vertex, of weight the sum of the weights of its arcs counted with multiplicity, and $\mathrm{OPT}$ is the minimum weight of a tour. The standard LP relaxation is

$$
\mathrm{LP} = \min \Big\{ \sum_{a \in A} w(a)\,x_a : x(\delta^{+}(U)) \ge 1 \ \text{for all } \emptyset \ne U \subsetneq V,\ \ x(\delta^{+}(v)) = x(\delta^{-}(v)) \ \text{for all } v \in V,\ \ x \ge 0 \Big\},
$$

where $\delta^{+}(U)$ and $\delta^{-}(U)$ are the arcs leaving and entering $U$. Then $\mathrm{OPT} \le 22 \cdot \mathrm{LP}$ for every instance, and for every fixed $\varepsilon > 0$ there is a polynomial-time algorithm that outputs a tour of weight at most $(22 + \varepsilon)\,\mathrm{LP}$, hence at most $(22+\varepsilon)\,\mathrm{OPT}$.

## Expansion

The algorithm follows the Svensson–Tarnawski–Végh framework. An optimal LP solution induces a laminar family of tight sets and dual variables, and the instance is reduced to *vertebrate pairs*: instances with a distinguished closed walk (the backbone) such that every tight set is visited by it, together with an algorithm for the *subtour cover* problem. Traub and Vygen replace the reduction to irreducible instances by a direct, more economical reduction to vertebrate pairs, prove that a variant of the vertebrate-pair algorithm has a much smaller ratio, and combine the pieces; the loss factors of the individual steps compose to $22$, while the polynomial-time algorithm loses an additional $\varepsilon$.

A formalization needs LP duality for the ATSP relaxation with a laminar dual, the reduction from ATSP to vertebrate pairs with its loss factor, the vertebrate-pair algorithm with its loss factor, and the composition argument.

Relation to earlier work: this improves the constant of the first constant-factor approximation algorithm for ATSP, due to Svensson, Tarnawski and Végh, whose reduction to structured instances it refines; the two results are related but not the same statement.

Key unstated prerequisites needed before this node is ready for formalization:

- Equivalence of the closed-walk formulation with the metric-closure formulation of ATSP, and validity of the LP relaxation ($\mathrm{LP} \le \mathrm{OPT}$).
- Existence of an optimal dual solution supported on a laminar family of vertex sets (uncrossing).
- Subtour cover and the Svensson–Tarnawski–Végh lemma that an algorithm for it with guarantee $\kappa$ yields ATSP algorithms with ratio depending linearly on $\kappa$.
- Reduction of general instances to vertebrate pairs and the approximation guarantee for vertebrate pairs.

## Depends on

None.

## Proof depends on

None.

## Sources

- V. Traub and J. Vygen, "An improved approximation algorithm for the asymmetric traveling salesman problem", SIAM Journal on Computing 51(1) (2022), 139–173, [https://doi.org/10.1137/20m1339313](https://doi.org/10.1137/20m1339313) (main result as stated in the abstract: a $(22+\varepsilon)$-approximation for every $\varepsilon > 0$ and the integrality ratio bound $22$).
