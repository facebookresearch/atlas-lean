# Hoberg–Rothvoss logarithmic additive gap for bin packing

Hoberg and Rothvoss gave a randomized polynomial-time algorithm that packs any bin packing instance into $\mathrm{OPT}_f + O(\log \mathrm{OPT}_f)$ bins, where $\mathrm{OPT}_f$ is the Gilmore–Gomory configuration LP value; hence the LP's additive integrality gap is $O(\log \mathrm{OPT})$.

**Theorem (Hoberg and Rothvoss, 2017).** A bin packing instance is given by distinct sizes $s_1, \dots, s_n \in (0, 1]$ and multiplicities $b_1, \dots, b_n \in \mathbb{Z}_{\ge 1}$ ($b_i$ items of size $s_i$). Let $\mathcal{C} = \{ p \in \mathbb{Z}_{\ge 0}^{n} : \sum_i p_i s_i \le 1 \}$ be the set of configurations. The *Gilmore–Gomory LP* is

$$
\mathrm{OPT}_f = \min \Bigl\{ \sum_{p \in \mathcal{C}} x_p \;:\; \sum_{p \in \mathcal{C}} p_i\, x_p \ge b_i \ (1 \le i \le n),\ x \ge 0 \Bigr\},
$$

and $\mathrm{OPT}$ is the least number of unit-capacity bins into which all items can be packed. There is an absolute constant $c$ and a randomized algorithm whose expected running time is polynomial in $\sum_{i} b_i$ and which always outputs a packing of all items into at most $\mathrm{OPT}_f + c \log(\mathrm{OPT}_f + 2)$ bins. In particular, every instance satisfies $\mathrm{OPT} \le \mathrm{OPT}_f + O(\log \mathrm{OPT}_f)$ for $\mathrm{OPT}_f \ge 2$, so the additive integrality gap of the Gilmore–Gomory LP is $O(\log \mathrm{OPT})$.

## Expansion

Rothvoss's earlier approach rounds an LP solution in rounds using the Lovett–Meka partial-colouring algorithm from discrepancy theory, where items are grouped so that the rounding error per round is controlled; it lost an extra $\log \log \mathrm{OPT}$ factor. The new ingredient is a two-stage packing: items are first packed into *containers* (configurations of items of similar size), and containers are then packed into bins. Working with a container LP, one gluing-and-grouping step per size class ensures that every round of partial colouring with the Lovett–Meka algorithm decreases the fractional support geometrically while increasing the cost by $O(1)$, and $O(\log \mathrm{OPT}_f)$ rounds suffice. The LP itself is solved approximately in polynomial time by the ellipsoid method with a knapsack separation oracle (as in Karmarkar–Karp), with only an additive $O(1)$ loss.

A formalization needs the configuration LP and its approximate solvability, the Lovett–Meka partial colouring theorem, the container reformulation, and the per-round cost and support accounting.

Key unstated prerequisites needed before this node is ready for formalization:

- Approximate solution of the Gilmore–Gomory LP to within an additive constant in time polynomial in $\sum_i b_i$ (ellipsoid method on the dual with a knapsack separation oracle).
- Lovett–Meka partial colouring: for vectors $v_1, \dots, v_m$ and parameters $\lambda_j$ with $\sum_j e^{-\lambda_j^{2}/16} \le n/16$, a randomized polynomial-time algorithm moves a fractional point to one with at least half its coordinates integral and each $|\langle v_j, x_{\mathrm{end}} - x_{\mathrm{start}}\rangle| \le \lambda_j \|v_j\|_2$.
- Support bound for basic solutions of the configuration LP (at most $n$ nonzero coordinates).
- Container packing lemma: packing items into containers and containers into bins changes the LP value by at most an additive $O(1)$ per round.

## Depends on

None.

## Proof depends on

- [Linear programs are solvable in polynomial time](../../../../Geometry/convex-geometry/linear-and-integer-optimization/polynomial-time-linear-programming/linear-programs-are-solvable-in-polynomial-time.md)
- [Basic feasible points are the extreme points](../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/basic-feasible-solutions/is-basic-pt-iff-mem-extreme-points.md)

## Sources

- R. Hoberg and T. Rothvoss, "A logarithmic additive integrality gap for bin packing", Proceedings of the Twenty-Eighth Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2017), 2616–2625, [https://doi.org/10.1137/1.9781611974782.172](https://doi.org/10.1137/1.9781611974782.172) (main theorem, as stated in the abstract and introduction: a randomized algorithm with expected polynomial running time using at most $\mathrm{OPT}_f + O(\log \mathrm{OPT}_f)$ bins).
