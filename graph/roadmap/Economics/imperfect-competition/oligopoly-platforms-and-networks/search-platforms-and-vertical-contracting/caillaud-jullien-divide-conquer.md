# Caillaud-Jullien divide-and-conquer

In competition among matchmaking intermediaries with cross-side network effects, a challenger wins users by subsidizing one side and recouping on the other; when users must register exclusively and do not know where their partners are, equilibrium is efficient and intermediaries earn zero profit.

**Setting.** The following matching game makes the claims precise. Two intermediaries without costs serve two sides of users, each side a unit mass, who benefit only from successful matches with the other side. Every user has one partner on the other side, and a match with it is worth $1$. Users do not know where their partners register: one who joins an intermediary that a mass $m$ of the other side has joined is matched there with probability $m$. Intermediaries post for each side a registration fee, which may be any real number and so also a subsidy, and a transaction fee between $0$ and $1$ per user and match. Users choose where to register after observing fees; in the exclusive regime each user registers with at most one intermediary, while in the nonexclusive regime users may multihome, and the gains from the two intermediaries add up. In the exclusive regime matching is efficient exactly when all users are on a common intermediary; intermediaries have identical matching technologies.

**Theorem (Caillaud and Jullien 2003), in this game.** (a) Divide-and-conquer: in the exclusive regime, against an incumbent that attracts all users and earns a positive profit, an entrant can profitably capture the market by offering one side a negative registration fee that makes joining dominant, and charging the other side up to the value of reaching the subsidized side.

(b) Exclusive services: in every equilibrium of the exclusive regime in which the fees are not random and the users' registrations are optimal after every choice of fees, all users, up to mass zero, register with one intermediary, the allocation is efficient, and the active intermediary earns zero profit. In one such equilibrium both intermediaries pay every user $1$ for registering and charge every user $1$ for a match.

(c) Nonexclusive services: equilibria may involve multihoming and positive intermediary profits. For example, both charge every user $1$ for registering and nothing for a match, all users join both, and each intermediary earns $2$.

In (b) it matters that users do not know where their partners register. If there are only two pairs of partners and they do know, the two intermediaries can serve one pair each at the fees $-1$ and $1$ of the example in (b): every user gets $1$, which either intermediary guarantees, so no intermediary can earn more than zero. Concentration is then efficient but not necessary.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Users' registration is a coordination game; the entrant breaks the bad coordination by making registration dominant for one side.
- Pricing to the second side extracts its gain from meeting the now-registered first side.
- In the exclusive regime let $U_1,U_2\ge0$ be the equilibrium payoffs of users on the two sides, and let one intermediary have the masses $m_1,m_2$ of them. The other one can offer side 1 the registration fee $-(U_1+1-m_2+\varepsilon)$ and the transaction fee $1$, and side 2 the registration fee $1-U_2-\varepsilon$ and no transaction fee. A side-1 user gets at most $U_1+1-m_2$ elsewhere, so all of side 1 joins; then side 2 gets at most $U_2$ elsewhere and joins too. So the equilibrium profit of this other intermediary is at least $1+m_2-U_1-U_2$, and with the sides exchanged at least $1+m_1-U_1-U_2$.
- Under exclusivity, any positive profit therefore invites a divide-and-conquer deviation by the rival, giving zero profit: if one intermediary has all users, it earns $2-U_1-U_2$, and the rival, who earns nothing, could earn almost as much.
- Efficiency follows because splitting users loses matches. Let $Z$ be the total value of the matches and $M$ the largest of the four masses. The two profits are not negative and add up to $Z-U_1-U_2$, so $Z\ge1+M$ by the first step. Also $Z\le2M$, since the masses of one side add up to at most $1$. Hence $M=1$ and $Z=2$, and all users are with one intermediary.
- Under multihoming, the subsidized side can join both, weakening the deviation and allowing positive profits. In the example of (c) nobody can earn more than $2$, the value of all matches at one intermediary, because users can decline each intermediary's offer separately.

## Sources

- Bernard Caillaud and Bruno Jullien, Chicken and egg: competition among intermediation service providers, RAND Journal of Economics 34(2) (2003), 309-328: [doi:10.2307/1593720](https://doi.org/10.2307/1593720)
