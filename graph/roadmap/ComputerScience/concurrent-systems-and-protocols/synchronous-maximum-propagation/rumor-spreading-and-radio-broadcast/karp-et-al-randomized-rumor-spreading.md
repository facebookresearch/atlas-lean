# Karp–Schindelhauer–Shenker–Vöcking: rumor spreading with O(n log log n) transmissions

In the random phone call model with $n$ players, a rumor can be spread to all players in $O(\ln n)$ rounds with only $O(n \ln \ln n)$ transmissions, any address-oblivious algorithm needs $\Omega(n \ln \ln n)$ transmissions, and any algorithm finishing in $O(\ln n)$ rounds needs $\omega(n)$ transmissions.

**Theorem (Karp, Schindelhauer, Shenker and Vöcking, 2000).** In the *random phone call model*, $n$ players communicate in synchronous rounds; in every round each player calls a communication partner chosen uniformly at random, independently of all other choices, and over each established connection either endpoint may transmit rumors to the other. A rumor starts at one player and must reach all players with probability $1 - O(n^{-c})$ for a constant $c > 0$ (with high probability); the *communication cost* is the number of transmissions of the rumor, a transmission being one sending of the rumor over one connection, and the rumor may be accompanied by $O(\log \log n)$ bits of control information (such as an age counter), which are not counted separately. An algorithm is *address-oblivious* if the addresses of communication partners never influence a player's behaviour: a player's state, and hence its decision whether to transmit the rumor over a connection, depend only on its own random choices, on the round number and on the rumors and control information it has received, not on the identities of the partners it called or was called by.

1. (Upper bound.) There is an algorithm that informs all players with high probability within $O(\ln n)$ rounds using $O(n \ln \ln n)$ transmissions of the rumor.
2. (Address-oblivious lower bound.) Every address-oblivious algorithm that informs all players with high probability sends $\Omega(n \ln \ln n)$ transmissions of the rumor in expectation, regardless of the number of rounds it uses.
3. (Time–communication trade-off.) Every algorithm in the random phone call model, address-oblivious or not, that informs all players with high probability within $O(\ln n)$ rounds sends $\omega(n)$ transmissions of the rumor in expectation.

For comparison, the pure push algorithm, in which every informed player pushes the rumor to its called partner in every round until a fixed round $\Theta(\ln n)$, without any other stopping rule, needs $\Theta(n \ln n)$ transmissions.

## Expansion

The upper bound is the median-counter algorithm, which combines push and pull. The rumor carries an age counter of $O(\log \log n)$ bits. In a first phase informed players push, and a player increases its counter when it learns that a majority of the players it communicated with in a round already hold a counter at least as large as its own (the median rule); this lets the number of informed players grow to a constant fraction of $n$ with $O(n)$ transmissions in total. Then pull transmissions, in which uninformed callers obtain the rumor from informed partners, square the fraction of uninformed players in every round, so that $O(\ln \ln n)$ further rounds suffice; players stop transmitting once their counter exceeds a threshold of order $\ln \ln n$, which happens without global coordination and keeps the total at $O(n \ln \ln n)$ with high probability. The address-oblivious lower bound tracks, round by round, how much the fraction of uninformed players can shrink given the number of transmissions in that round: since transmissions cannot be directed at uninformed players, a round with $\beta n$ transmissions reduces the uninformed fraction $u$ to roughly $u e^{-\beta}$ in the best case, and driving it below $1/n$ costs $\Omega(n \ln \ln n)$ transmissions in total. Part 3 is a separate argument about how fast the informed set can grow when only $O(n)$ transmissions are made over $O(\ln n)$ rounds.

Key unstated prerequisites needed before this node is ready for formalization:

- The random phone call model: independent uniform choice of partners in every round, the push and pull directions of a connection, and the counting of transmissions per rumor.
- Address-oblivious algorithms, and the source's notion of success with high probability.
- Concentration bounds for the numbers of informed players in the push and pull phases.

## Depends on

None.

## Proof depends on

None.

## Sources

- Richard M. Karp, Christian Schindelhauer, Scott Shenker and Berthold Vöcking, "Randomized rumor spreading", Proceedings of the 41st Annual Symposium on Foundations of Computer Science (FOCS 2000), IEEE (2000), 565–574, [https://doi.org/10.1109/sfcs.2000.892324](https://doi.org/10.1109/sfcs.2000.892324) (main results, stated in the abstract).
