# With multidimensional signals the unique equilibrium can be nonmonotone

Monotone equilibria need not exist when signals are multidimensional. Three private-value bidders, each with reserve price $0$: $X$ and $Y$ are independent fair coin flips in $\{0, 1\}$ and $Z$ is independent and uniform on $[0, 1] \cup [2, 3]$; bidder 1 observes $(X, Y)$ and has value $6X$, while bidders 2 and 3 both observe $(Y, Z)$ and have value $7$ if $Y = 1$ and $Z \in [2, 3]$ and $Z$ otherwise. This first-price auction has a unique equilibrium outcome, and every equilibrium is, up to null events, pure and nonmonotone: bidders 2 and 3 bid their value, and bidder 1 bids $l$ or $0$ when $X = 0$, $3$ at signal $(1, 0)$ and $1$ at signal $(1, 1)$. The signals are affiliated but have no joint density, so the example does not satisfy Assumption A.2.

## Proof sketch

Bidders 2 and 3 share their value as common knowledge, so Bertrand competition makes them bid it. At $(1, 0)$ bidder 1 faces a rival bid uniform on $[0, 1] \cup [2, 3]$ and the unique best reply is $3$; at $(1, 1)$ any bid below $7$ wins only when the rival bid is uniform on $[0, 1]$, and the unique best reply is $1$. The signal $Y$ is not affiliated with the rivals' bids even though their bid is a nondecreasing function of affiliated variables.

## Depends on

- [Asymmetric first-price auctions with affiliated signals](asymmetric-first-price-auctions-with-affiliated-signals.md)

## Proof depends on

None.

## Sources

- Philip J. Reny and Shmuel Zamir, "On the Existence of Pure Strategy Monotone Equilibria in Asymmetric First-Price Auctions", Econometrica 72(4) (2004), 1105–1125, doi:10.1111/j.1468-0262.2004.00527.x, Section 5, Proposition 5.1 and the argument following it (pp. 1116–1118).
