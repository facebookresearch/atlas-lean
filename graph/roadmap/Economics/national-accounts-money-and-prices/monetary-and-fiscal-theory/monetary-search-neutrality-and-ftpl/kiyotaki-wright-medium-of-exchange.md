# Kiyotaki-Wright commodity money equilibria

In the three-type Kiyotaki-Wright economy, steady-state equilibria exist in which agents either accept only lower-storage-cost goods or speculatively accept costlier but more marketable goods, depending on storage costs and patience, and fiat money can circulate with value.

**Setting.** A [Kiyotaki-Wright search economy](kiyotaki-wright-search-economy.md) with three equal-mass types $i\in\{1,2,3\}$; type $i$ consumes good $i$ and produces good $i+1$ (mod $3$); storage costs satisfy $0<c_1<c_2<c_3$; consumption utility $u>c_3$; discount factor $\beta\in(0,1)$; random pairwise matching. Strategies are stationary acceptance rules.

**Theorem (Kiyotaki and Wright 1989).**

1. A stationary Nash equilibrium with a stationary inventory distribution exists for all parameters.
2. Describe a profile by the shares of the types $1,2,3$ that hold their own production good. With one uniform match per period, costs charged on the inventory that enters the match and at the same point as the consumption payoff, and the other best-response inequalities maintained, the fundamental profile with shares $(1,1/2,1)$ is consistent with type 1 rejecting good 3 iff $c_3-c_2\ge u/6$. The speculative profile with shares $(1/\sqrt{2},\sqrt{2}-1,1)$ is consistent with accepting it iff $c_3-c_2\le(\sqrt{2}-1)u/3$. At equality the type is indifferent. These tests use profile-specific shares and do not classify intermediate mixed profiles.
3. Adding an intrinsically worthless fiat object with zero storage cost, there are parameter values with steady-state equilibria in which fiat money is universally accepted, alongside the nonmonetary equilibrium in which it is never accepted.

## Expansion

- Write value functions for each type and inventory; trading decisions compare continuation values net of storage costs.
- Compute the steady-state inventory distribution induced by each candidate strategy profile.
- Verify best responses profile by profile; the incentive of type 1 reduces to comparing $c_3-c_2$ with the marketability gain $\Gamma(\beta,u)$.

## Depends on

- [Kiyotaki-Wright search economy](kiyotaki-wright-search-economy.md)

## Proof depends on

None.

## Sources

- Nobuhiro Kiyotaki and Randall Wright, On money as a medium of exchange, Journal of Political Economy 97(4), 927-954, 1989: [doi:10.1086/261634](https://doi.org/10.1086/261634)
