# Rochet-Tirole competing platform price structure

In two-sided markets the total per-transaction price follows a Lerner-type rule, while its split between buyers and sellers follows the ratio of side elasticities; with competing platforms and multihoming, buyers' own-brand elasticity and sellers' elasticity scaled by buyer loyalty replace the monopoly elasticities.

**Setting.** Buyers and sellers interact on platforms charging per-transaction prices $p^B,p^S$, with joint marginal cost $c$ per transaction. Transaction volume under a monopoly platform is $D^B(p^B)D^S(p^S)$ with elasticities $\eta^B=-p^BD^{B\prime}/D^B>0$ and $\eta^S=-p^SD^{S\prime}/D^S>0$. With two symmetric competing platforms, $\eta^B_o>0$ denotes buyers' own-brand elasticity and $\sigma\in(0,1]$ the buyers' single-homing (loyalty) index, as defined in the source.

**Theorem (Rochet and Tirole 2003).** (a) At a differentiable interior optimum with positive volume, the prices of a monopoly platform satisfy

$$
p^B+p^S-c=\frac{p^B}{\eta^B}=\frac{p^S}{\eta^S}.
$$

(b) In a symmetric interior equilibrium between competing platforms in the source's model, with seller multihoming and steering,

$$
p^B+p^S-c=\frac{p^B}{\eta^B_o}=\frac{p^S}{\eta^S/\sigma}.
$$

At an interior solution with positive prices, the price ratio equals the ratio of the two effective elasticities evaluated at that solution. This identity does not by itself sign a comparative static that changes the side-specific demand curves.

## Depends on

- [Monopoly markup equals the inverse elasticity of demand](../../lerner-rule/lerner-of-is-local-max.md)

## Proof depends on

- [Monopoly markup equals the inverse elasticity of demand](../../lerner-rule/lerner-of-is-local-max.md)

## Expansion

- Monopoly profit $(p^B+p^S-c)D^B(p^B)D^S(p^S)$ gives first-order conditions whose ratio equates $p^B/\eta^B$ and $p^S/\eta^S$ with the total markup.
- Under competition, a platform cutting $p^B$ steals buyers, so buyers' own-brand elasticity enters.
- Multihoming sellers steer buyers. For a seller who already accepts the other platform, joining a platform adds only the transactions of its loyal buyers, while the seller price applies to all its transactions; derive from this acceptance condition that the seller elasticity is scaled by $1/\sigma$. Multihoming by itself does not give this factor.
- Symmetry and the equilibrium first-order conditions yield (b).

## Sources

- Jean-Charles Rochet and Jean Tirole, Platform competition in two-sided markets, Journal of the European Economic Association 1(4) (2003), 990-1029: [doi:10.1162/154247603322493212](https://doi.org/10.1162/154247603322493212)
