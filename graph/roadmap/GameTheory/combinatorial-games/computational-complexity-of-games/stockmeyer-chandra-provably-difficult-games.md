# Stockmeyer–Chandra: the formula game $G_3$ is EXPTIME-complete

In Stockmeyer and Chandra's game $G_3$, two players alternately flip exactly one of their own Boolean variables, and a player loses when its own 12-DNF formula becomes true after its move; deciding whether a player can force a win is EXPTIME-complete, so it needs exponential time infinitely often.

**Theorem (Stockmeyer and Chandra, 1979).** A position of the game $G_3$ is a tuple $(\tau, \mathrm{W\text{-}LOSE}, \mathrm{B\text{-}LOSE}, \alpha)$, where $X$ and $Y$ are disjoint finite sets of Boolean variables owned by the players $\mathrm W$ and $\mathrm B$; $\mathrm{W\text{-}LOSE}$ and $\mathrm{B\text{-}LOSE}$ are formulas over $X \cup Y$ in 12-DNF (disjunctions of conjunctions of at most $12$ literals); $\alpha$ is a truth assignment to $X \cup Y$, with $X$ and $Y$ nonempty; and $\tau \in \{\mathrm W, \mathrm B\}$ is the player to move. A move of $\mathrm W$ changes the value of exactly one variable in $X$, and a move of $\mathrm B$ changes exactly one variable in $Y$; passing is not allowed. A player loses if its own formula ($\mathrm{W\text{-}LOSE}$ for $\mathrm W$, $\mathrm{B\text{-}LOSE}$ for $\mathrm B$) is true after one of its own moves, and play then stops; accordingly, a position in which the formula of the player who is not to move is true is terminal, that player having lost. A player *forces a win* if it has a strategy under which, against every strategy of the opponent, the opponent loses after finitely many moves; a play that never ends is a win for neither player. Then deciding, given a position of $G_3$ with variable indices written in binary, whether $\mathrm W$ can force a win is $\mathrm{EXPTIME}$-complete under logspace reductions, hence under polynomial-time reductions. Consequently there is a constant $c > 0$ such that every deterministic algorithm for this problem runs for more than $2^{|\pi|^{c}}$ steps on infinitely many positions $\pi$, where $|\pi|$ is the length of the encoding of $\pi$.

## Expansion

Membership: a position is determined by the assignment and the player to move, so there are at most $2^{|X| + |Y| + 1}$ positions, and each player to move has a legal move because $X$ and $Y$ are nonempty. Because the position graph has cycles, backward induction from terminal positions is not enough; the set $A$ of positions from which $\mathrm W$ forces a win is the least fixed point (attractor) of the following monotone operator: a position with $\mathrm W$ to move is added if $\mathrm{B\text{-}LOSE}$ is true at it, or if it is not terminal and some move of $\mathrm W$ leaves $\mathrm{W\text{-}LOSE}$ false and leads to a position already in the set, and a nonterminal position with $\mathrm B$ to move is added if every move of $\mathrm B$ either makes $\mathrm{B\text{-}LOSE}$ true or leads to a position already in the set. Iterating from the empty set reaches $A$ after at most exponentially many rounds, each computable in exponential time; positions outside $A$ include those from which $\mathrm B$ can keep play going forever. Hardness: a standard route, sketched here, encodes the computations of alternating Turing machines with polynomially bounded space, whose acceptance problem is $\mathrm{EXPTIME}$-complete because alternating polynomial space equals deterministic exponential time: the assignment stores a configuration, the players' flips update it, and each player's losing formula detects an improper update by that player.

The time lower bound combines hardness with the deterministic time hierarchy. Let $L \in \mathrm{EXPTIME}$ be a language that cannot be decided in deterministic time $2^{n}$ (it exists by the hierarchy theorem), and let $f$ be the reduction from $L$ to the $G_3$ problem, with $|f(x)| \le |x|^{a} + a$ for a constant $a$. If an algorithm decided the $G_3$ problem within $2^{|\pi|^{c}}$ steps on all but finitely many positions, for some $c < 1/a$, then composing it with $f$ would decide $L$ within $2^{n}$ steps for all large $n$, a contradiction; so the bound fails on infinitely many positions.

Key unstated prerequisites needed before this node is ready for formalization:

- Alternating Turing machines with polynomially bounded space and the theorem that they accept exactly the languages in $\mathrm{EXPTIME}$.
- Reachability games on finite graphs: least fixed points of the controllable-predecessor operator and the winning region they define, with infinite plays counted as not winning.
- The source's encoding of configurations and transitions by assignments and 12-DNF formulas, and the proof that deviations from faithful simulation lose.
- A deterministic time hierarchy theorem separating $2^{n}$ from a larger exponential bound.

## Depends on

- [EXPTIME-completeness](../../../TheoryOfComputation/complexity-classes/polynomial-time-on-single-tape-machines/exptimecomplete.md)
- [Exponential-time membership](../../../TheoryOfComputation/complexity-classes/polynomial-time-on-single-tape-machines/in-exptime.md)

## Proof depends on

- [EXPTIME-completeness](../../../TheoryOfComputation/complexity-classes/polynomial-time-on-single-tape-machines/exptimecomplete.md)
- [Exponential-time membership](../../../TheoryOfComputation/complexity-classes/polynomial-time-on-single-tape-machines/in-exptime.md)

## Sources

- Larry J. Stockmeyer and Ashok K. Chandra, "Provably difficult combinatorial games", *SIAM Journal on Computing* 8(2), 1979, 151–174, [https://doi.org/10.1137/0208013](https://doi.org/10.1137/0208013) (main theorems, stated in the abstract: exponential-time completeness under logspace reducibility of the outcome problems for the paper's games, including $G_3$, and the resulting exponential lower bound infinitely often).
- Aviezri S. Fraenkel and David Lichtenstein, "Computing a perfect strategy for $n \times n$ chess requires time exponential in $n$", *Journal of Combinatorial Theory, Series A* 31(2), 1981, 199–214, [https://doi.org/10.1016/0097-3165%2881%2990016-9](https://doi.org/10.1016/0097-3165%2881%2990016-9) (statement of the rules of $G_3$ and its exponential-time completeness, credited to Stockmeyer and Chandra).
- Aviezri S. Fraenkel and David Lichtenstein, "Computing a perfect strategy for $n \times n$ chess requires time exponential in $n$", *Automata, Languages and Programming (ICALP 1981)*, Lecture Notes in Computer Science 115, Springer, 1981, 278–293, [https://doi.org/10.1007/3-540-10843-2_23](https://doi.org/10.1007/3-540-10843-2_23) (Section 2, the definition of the positions, moves and losing rule of $G_3$ and the attribution of its completeness to Stockmeyer and Chandra).
