# Bulow planned obsolescence

Bulow shows that a monopolist that sells its durable good without commitment builds in too little durability, because a shorter-lived product reduces the competition it faces from its own past output, while a renting monopolist that produces new units in both periods chooses durability efficiently.

**Setting.** Take a two-period version of the durable-goods monopoly model with linear per-period inverse demand for services $r=a-bx$, $a,b>0$, and discount factor $\delta\in(0,1)$. A unit produced in period 0 delivers one unit of service in period 0 and $d\in[0,1]$ units in period 1, where the durability $d$ is chosen by the monopolist at unit production cost $k(d)$, with $k$ twice differentiable, increasing and strictly convex. Units produced in period 1 cost $k(0)$ per unit. The efficient durability $d^e$ minimizes the discounted cost of delivering a given service plan in which new units are produced in both periods. Durability then saves replacement units, so $k'(d^e)=\delta k(0)$; $d^e$ is assumed interior. It need not minimize the ratio $k(d)/(1+\delta d)$.

**Theorem (Bulow 1986).** A renting monopolist that produces new units in both periods chooses $d=d^e$. A selling monopolist without commitment chooses durability strictly below $d^e$ whenever its optimal period-0 output is positive and its optimal durability is interior.

## Expansion

- A renter internalizes the full service stream of every unit, so it minimizes the discounted cost of its service plan, giving $d^e$ when the plan has new units in both periods.
- A seller's period-1 output responds to the inherited service stock $d\,x_0$; higher $d$ raises this stock and lowers the period-1 price buyers expect.
- Writing the seller's profit as a function of $(x_0,d)$ and differentiating at $d^e$ shows the strategic term from the period-1 reaction is strictly negative.
- Strict convexity of $k$ then implies the optimum lies strictly below $d^e$.

## Depends on

- [Durable-goods monopoly model](durable-goods-monopoly-model.md)

## Proof depends on

- [Durable-goods monopoly model](durable-goods-monopoly-model.md)
- [Bulow selling versus renting](bulow-durable-renting-selling.md)

## Sources

- [Bulow (1986), An Economic Theory of Planned Obsolescence, Quarterly Journal of Economics 101](https://doi.org/10.2307/1884176)
