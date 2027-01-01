# Ben-David–Borodin–Karp–Tardos–Wigderson: relations between adversary models in online algorithms

Ben-David, Borodin, Karp, Tardos and Wigderson showed for request–answer games that randomization does not help against adaptive offline adversaries, and that competitiveness against adaptive online and oblivious adversaries combines to competitiveness against adaptive offline ones.

**Theorem (Ben-David–Borodin–Karp–Tardos–Wigderson, 1994).** Consider a request–answer game: a minimization problem in which an adversary issues requests one at a time, an online algorithm answers each request irrevocably before the next is issued, and the cost is a function of the finite request–answer sequence. Competitive ratios are measured against three adversaries: the *oblivious* adversary fixes the request sequence in advance and pays the optimal offline cost; the *adaptive online* adversary chooses each request after seeing the algorithm's previous answers and must serve it online itself; the *adaptive offline* adversary chooses requests adaptively and pays the optimal offline cost of the resulting sequence. Then: (a) if some randomized online algorithm is $c$-competitive against every adaptive offline adversary, then some deterministic online algorithm is $c$-competitive; (b) if some randomized online algorithm is $c$-competitive against every adaptive online adversary and some randomized online algorithm is $d$-competitive against every oblivious adversary, then some randomized online algorithm is $cd$-competitive against every adaptive offline adversary. Consequently, if some randomized online algorithm is $c$-competitive against every adaptive online adversary, then some deterministic online algorithm is $c^2$-competitive.

## Expansion

For (a), view the game as a game tree whose nodes are request–answer histories; the deterministic algorithm answers each request with an answer that keeps the randomized algorithm's guaranteed value (the largest expected value, over adaptive offline continuations, of its cost minus $c$ times the optimal offline cost) from increasing, which is possible by averaging the conditional continuation values over the current answer, if the game is finite; infinite games need a limiting argument under attainment hypotheses. For (b), an adaptive offline adversary playing against the given algorithm is converted into an adaptive online adversary that serves the requests by simulating the $d$-competitive oblivious algorithm with fresh independent randomness hidden from the adaptive offline chooser, whose expected cost is at most $d$ times the offline optimum of the generated sequence; applying the $c$-competitiveness against this online adversary yields the product bound. The corollary combines (b) with (a).

Key unstated prerequisites needed before this node is ready for formalization:

- Request–answer games and the formal definitions of oblivious, adaptive online and adaptive offline adversaries.
- Randomized online strategies and their expected competitive ratios.
- The averaging argument on the game tree that turns a randomized strategy into a deterministic one against adaptive offline adversaries, including the conditions under which the guaranteed value is attained.

## Depends on

- [Randomized online strategies against an oblivious adversary](randomized-online-strategies.md)
- [Online request-serving problem and competitive ratio](online-problem-and-competitive-ratio.md)

## Proof depends on

- [Randomized online strategies against an oblivious adversary](randomized-online-strategies.md)
- [Online request-serving problem and competitive ratio](online-problem-and-competitive-ratio.md)
- [Adaptive and oblivious adversaries coincide for deterministic strategies](adaptive-equals-oblivious-for-deterministic-strategies.md)

## Sources

- S. Ben-David, A. Borodin, R. Karp, G. Tardos and A. Wigderson, “On the power of randomization in on-line algorithms”, *Algorithmica* 11(1) (1994), 2–14, [doi:10.1007/bf01294260](https://doi.org/10.1007/bf01294260) (main theorems relating the adversary models, as stated in the abstract and introduction).
