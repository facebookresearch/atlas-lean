# Salop circular-city symmetric price equilibrium

In Salop's circular city with equally spaced firms and a covered market, the symmetric price equilibrium marks up marginal cost by the transport rate divided by the number of firms, so prices fall toward cost as firms crowd the circle.

**Setting.** A unit mass of consumers is uniform on a circle of circumference $1$; each buys at most one unit, valued at $v$. There are $n\ge 2$ firms equally spaced at distance $1/n$, with constant marginal cost $c\ge 0$ and linear transport cost $t>0$ per unit distance. This is a locally differentiated-products Bertrand game: near symmetric prices firm $i$'s demand is continuous and depends on its own and its two neighbors' prices. Demand is not continuous globally: with $n=3$, $t=3$, $v=10$ and both rivals at price $2$, an interval of tied consumers switches when firm $i$'s price crosses $1$.

**Theorem (Salop 1979).** If $v\ge c+\frac{3t}{2n}$, the unique symmetric pure price equilibrium is

$$
p^*=c+\frac{t}{n},
$$

in which every consumer buys and each firm earns $t/n^2$.

**Proof.** If both neighbors charge $p$ and firm $i$ charges $p_i$ near $p$, the marginal consumer on each side is at distance $x=(p-p_i+t/n)/(2t)$, so demand is $(p-p_i+t/n)/t$ as long as $v-p_i-tx\ge 0$. Profit $(p_i-c)(p-p_i+t/n)/t$ is strictly concave with maximizer $(p+c+t/n)/2$; symmetry gives $p^*=c+t/n$. The farthest consumer then has surplus $v-c-\frac{3t}{2n}\ge 0$. Raising the price may eventually move demand onto the steeper local-monopoly branch $2(v-p_i)/t$, which lowers profit further; undercutting enough to steal a neighbor's whole market requires $p_i\le c$, which yields nonpositive profit. Conversely, any symmetric covered equilibrium with a slack marginal consumer must satisfy the first-order condition, a kinked equilibrium with zero surplus at the margin has $p=v-t/(2n)\ge c+t/n$: with equality it is the equilibrium above (the case $v=c+\frac{3t}{2n}$), and at a strictly larger price lowering it is profitable, and an uncovered symmetric equilibrium would need $v<c+t/n$.

## Depends on

- [Differentiated-products Bertrand game](differentiated-bertrand-game.md)

## Proof depends on

- [Differentiated-products Bertrand game](differentiated-bertrand-game.md)

## Sources

- [Salop (1979), Monopolistic Competition with Outside Goods, Bell Journal of Economics 10](https://doi.org/10.2307/3003323)
