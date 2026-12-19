# Doty-Hajiaghayi theorem: leaderless deterministic chemical reaction networks compute all semilinear functions

Every semilinear function that maps zero to zero is stably computable by a chemical reaction network whose initial configuration contains only input molecules, without any auxiliary leader.

Let stable computation of $f:\mathbb N^k\to\mathbb N^l$ by a chemical reaction network be as in the deterministic-computation model, but with initial configurations $c_x$ containing exactly $x_i$ copies of each input species $X_i$ and no other molecules. Let $f$ have a semilinear graph.

**Theorem (Doty and Hajiaghayi, 2015).** Under the hypotheses above, if $f(0)=0$ then $f$ is stably computable by a leaderless chemical reaction network:

$$
f\ \text{semilinear and}\ f(0)=0\ \implies\ f\ \text{is stably computable from }c_x=\textstyle\sum_{i=1}^{k}x_iX_i .
$$

The hypothesis $f(0)=0$ is necessary, since the empty configuration admits no reactions and its output count is zero.

## Depends on

None.

## Proof depends on

- [Chen-Doty-Soloveichik theorem: deterministic chemical reaction networks compute exactly the semilinear functions](chen-doty-soloveichik-deterministic-crn-semilinear-functions.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Leaderless stable computation and why the empty input forces $f(0)=0$.
2. Decomposition of semilinear functions into finitely many eventually affine pieces.
3. Leaderless networks computing all pieces in parallel and combining them with min/max-type reactions.
4. Output-stability argument for correctness.

## Sources

- [D. Doty and M. Hajiaghayi, *Leaderless deterministic chemical reaction networks*, Natural Computing 14(2) (2015), 213-223.](https://doi.org/10.1007/s11047-014-9435-8)
