# Repeated auctions without commitment to future reserve prices

A seller with reservation value $0$ sells one object to $n \ge 2$ buyers whose valuations $v_i \in [0, 1]$ are independent with distribution $F$ and a twice continuously differentiable density $f > 0$ on $(0, 1)$. In each period $t = 0, \Delta, 2\Delta, \dots$, if the object is unsold, the seller announces a reserve price $p_t$ and runs a second-price auction with valid bids in $[p_t, 1]$; she can commit to the current reserve price but not to future ones. Seller and buyers discount at rate $r > 0$. Equilibria are buyer-symmetric perfect Bayesian equilibria, and with $\Pi_\Delta$ the seller's equilibrium profit,

$$
\Pi^* = \limsup_{\Delta \to 0} \sup \Pi_\Delta, \qquad \Pi_* = \liminf_{\Delta \to 0} \inf \Pi_\Delta.
$$

$\Pi^E$ is the profit of the efficient auction (a second-price auction with zero reserve), and $\Pi^M$ the seller's maximal profit under full commitment. The assumptions used are:

- **Assumption 1** $f(0) < \infty$;
- **Assumption 2** $\phi = \lim_{v \to 0} f'(v) v / f(v)$ exists and $\phi \in (-1, \infty)$;
- **Assumption 3** there are constants $0 < M \le 1 \le L < \infty$ and $\alpha > 0$ with $M v^\alpha \le F(v) \le L v^\alpha$ on $[0, 1]$;
- **Assumption 4** $v(1 - F(v))$ is concave on $[0, 1]$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Qingmin Liu, Konrad Mierendorff, Xianwen Shi and Weijie Zhong, "Auctions with Limited Commitment", American Economic Review 109(3) (2019), 876–910, doi:10.1257/aer.20170882, Section II, Section III, Assumptions 1–4 (pp. 885–888).
