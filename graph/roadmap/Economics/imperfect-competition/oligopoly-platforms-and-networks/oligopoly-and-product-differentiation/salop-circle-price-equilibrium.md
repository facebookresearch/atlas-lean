# Salop circular-city symmetric price equilibrium

In Salop's circular city with equally spaced firms and a covered market, the symmetric price equilibrium marks up marginal cost by the transport rate divided by the number of firms, so prices fall toward cost as firms crowd the circle.

**Setting.** A unit mass of consumers is uniform on a circle of circumference $1$; each buys at most one unit, valued at $v$. There are $n\ge 2$ firms equally spaced at distance $1/n$, with constant marginal cost $c\ge 0$ and linear transport cost $t>0$ per unit distance. This is a differentiated-products Bertrand game in which firm $i$'s demand depends on its own and its two neighbors' prices.

**Theorem (Salop 1979).** If $v\ge c+\frac{3t}{2n}$, the unique symmetric pure price equilibrium is

$$
p^*=c+\frac{t}{n},
$$

in which every consumer buys and each firm earns $t/n^2$.

**Proof.** If both neighbors charge $p$ and firm $i$ charges $p_i$ near $p$, the marginal consumer on each side is at distance $x=(p-p_i+t/n)/(2t)$, so demand is $(p-p_i+t/n)/t$ as long as $v-p_i-tx\ge 0$. Profit $(p_i-c)(p-p_i+t/n)/t$ is strictly concave with maximizer $(p+c+t/n)/2$; symmetry gives $p^*=c+t/n$. The farthest consumer then has surplus $v-c-\frac{3t}{2n}\ge 0$. Raising the price moves demand onto the steeper local-monopoly branch $2(v-p_i)/t$, which lowers profit further; undercutting enough to steal a neighbor's whole market requires $p_i\le c$, which yields nonpositive profit. Conversely, any symmetric covered equilibrium with a slack marginal consumer must satisfy the first-order condition, a kinked equilibrium with zero surplus at the margin would require $p>c+t/n$, where lowering price is profitable, and an uncovered symmetric equilibrium would need $v<c+t/n$.

## Depends on

- [Differentiated-products Bertrand game](differentiated-bertrand-game.md)

## Proof depends on

- [Differentiated-products Bertrand game](differentiated-bertrand-game.md)

## Sources

- [Salop (1979), Monopolistic Competition with Outside Goods, Bell Journal of Economics 10](https://doi.org/10.2307/3003323)
