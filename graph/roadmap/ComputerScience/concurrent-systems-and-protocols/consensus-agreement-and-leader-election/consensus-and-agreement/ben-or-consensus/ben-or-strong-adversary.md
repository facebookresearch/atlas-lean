# Strong adversary for Ben-Or's consensus protocol

Let $n$ and $f$ be integers with $n \ge 2$ and $0 \le f < n/2$. Each pair among the $n$ processes has a reliable channel for exchanging messages. There is no bound on message delay, clock drift or the duration of a step. A global clock with natural number ticks orders the steps but is not visible to the processes.

A schedule specifies an infinite sequence of process steps at strictly increasing ticks. A process that takes only finitely many steps has crashed. All others are correct. In a step, the scheduled process may receive a message and may toss a local coin. It then updates its state and may send one message to one process. Given its current state, the received input and any coin outcome, its response is deterministic. Tosses are independent across processes and steps, with probabilities $1/2$ for $0$ and $1/2$ for $1$.

A *strong adversary* chooses the next process and which pending message, if any, it receives. It has no computational bound and sees the entire history, including process states, message contents and past coin outcomes, but not future tosses. At most $f$ processes may crash, and every message sent to a correct process must eventually arrive, even if the sender later crashes.

## Depends on

- [Asynchronous message-passing systems](../../../distributed-execution-models/asynchronous-message-passing-systems.md)
- [Message channel semantics](../../../distributed-execution-models/message-channel-semantics.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Bernoulli distribution $\mathrm{Ber}(x, y, p)$](../../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/bernoulli-and-two-point-distributions/bernoulli-measure.md)
- [Independence of σ-fields, random variables and events](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Sources

- M. K. Aguilera and S. Toueg, [The correctness proof of Ben-Or’s randomized consensus algorithm](https://drive.google.com/file/d/1a8bmpcSlI8JqA0xb0_oPJBFh0JCA3Z0g/view), *Distributed Computing* 25 (2012) (published version, linked from the first author's homepage), §2 (steps, channels, schedule, coins and adversary) and §4 (crash bound).
