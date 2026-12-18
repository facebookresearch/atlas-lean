# From finitely many halting inputs to non-proliferation

Let $M$ range over deterministic single-tape Turing machines with a finite set of states containing a start state, an accepting state and a rejecting state. The tape alphabet consists of the bits $0$ and $1$ and a blank. The tape is infinite to the right only, and a left move on its first cell leaves the head on that cell. In each state other than the accepting and rejecting states, the state and the scanned symbol determine a new state, a symbol to write and a move left or right. On a binary word $w$, possibly empty, $M$ starts in its start state with $w$ written from the first cell, blanks after it and the head on the first cell. $M$ halts on $w$ when it reaches the accepting or the rejecting state.

There is a computable transformation of machine descriptions into finite safe normal programs $P_M$ with function symbols and constraints. Every answer set of $P_M$ is finite, and

$$
P_M \text{ is non-proliferous}
\quad\Longleftrightarrow\quad
\{w\in\{0,1\}^* : M \text{ halts on } w\} \text{ is finite}.
$$

Here non-proliferation means that the family of finite answer sets is finite, possibly empty.

## Depends on

- [Answer sets of normal programs with function symbols](answer-sets-of-normal-programs.md)
- [Non-proliferation](../../is-non-proliferous.md)
- [Frugality](../../is-frugal.md)

## Proof depends on

- [Frugality and non-proliferation for a prescribed answer-set family](../../finiteness-iff-of-answer-sets.md)

## Sources

- Lukas Gerlach, David Carral and Markus Hecher, [*Finite Groundings for ASP with Functions: A Journey through Consistency*](https://www.ijcai.org/proceedings/2024/0375.pdf), IJCAI 2024, §2 (p. 3387) and §4, Definition 4, and §4.1, proof of Lemma 4 and the paragraph immediately following it (p. 3389).
- Lukas Gerlach, David Carral and Markus Hecher, [*Finite Groundings for ASP with Functions: A Journey through Consistency (Technical Report)*](https://arxiv.org/abs/2405.15794v1), arXiv:2405.15794v1 (2024), Appendix C.1, Definitions 7 and 8 and the remarks following Definition 8 (pp. 11–12).
