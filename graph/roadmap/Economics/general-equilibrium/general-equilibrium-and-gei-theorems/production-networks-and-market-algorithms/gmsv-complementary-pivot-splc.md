# Complementary pivot algorithm for SPLC markets

Garg, Mehta, Sohoni and Vazirani extend Eaves' linear complementarity formulation to Arrow-Debreu markets with separable piecewise-linear concave utilities and give a Lemke-type algorithm that is strongly polynomial when the number of goods or agents is fixed.

**Setting.** Consider an Arrow-Debreu exchange market with $N$ agents and $M$ goods, rational data, and separable piecewise-linear concave (SPLC) utilities $u_i(x)=\sum_ju_{ij}(x_j)$, each $u_{ij}$ concave, nondecreasing and piecewise linear with finitely many segments. Let $K$ be the total number of segments. Assume the sufficient condition for existence used in the source, a strong-connectivity condition on the market's graph of agents and goods.

**Theorem (Garg, Mehta, Sohoni and Vazirani 2015).** There is a linear complementarity problem of size polynomial in $N$, $M$ and $K$ whose solutions give equilibria, together with a Lemke-type complementary pivot algorithm that, under the stated condition, terminates at a solution. The algorithm is strongly polynomial when $M$ or $N$ is bounded by a constant. Its path-following structure shows that computing an SPLC equilibrium lies in PPAD, and for linear utilities it gives a combinatorial interpretation of Eaves' algorithm.

## Expansion

- Introduce segment-wise spending variables and bang-per-buck levels to write optimality and clearing as an LCP generalizing Eaves' formulation.
- Show that, under the strong-connectivity condition, the Lemke path cannot end on a secondary ray.
- For bounded $M$ or $N$, bound the number of distinct pivots by a polynomial using the arrangement of hyperplanes in the low-dimensional space.
- Obtain PPAD membership by Todd's orientation of complementary pivoting paths.

## Depends on

- [Fisher and Arrow-Debreu markets with separable piecewise-linear concave utilities](../../computational-market-equilibrium/markets-with-separable-piecewise-linear-concave-utilities/splc-fisher-and-arrow-debreu-markets.md)

## Proof depends on

- [Eaves finite algorithm for linear exchange](eaves-linear-exchange-algorithm.md)

## Sources

- Garg, J., Mehta, R., Sohoni, M. and Vazirani, V. V. (2015). [A complementary pivot algorithm for market equilibrium under separable, piecewise-linear concave utilities, *SIAM Journal on Computing* 44, 1820-1847](https://doi.org/10.1137/140971002).
