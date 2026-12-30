# Correctness of Ben-Or's randomized consensus protocol

Let $n$ and $f$ be integers with $n \ge 2$ and $0 \le f < n/2$. For every assignment of input bits to the $n$ processes and every strong adversary allowing at most $f$ crashes, Ben-Or's randomized consensus protocol with independent fair local coins satisfies the following properties.

- **Uniform agreement.** In each execution, any two decisions give the same bit, even in different rounds or by the same process.
- **Uniform validity.** In each execution, every decision is the input bit of some process. Both safety requirements include decisions by processes that later crash.
- **Termination.** With probability $1$ over the coin tosses, all correct processes eventually decide. A correct process takes infinitely many steps, and a decision need not end its execution.

## Depends on

- [Strong adversary for Ben-Or's consensus protocol](ben-or-strong-adversary.md)
- [Ben-Or's randomized consensus protocol](ben-or-protocol.md)
- [Probability measure](../../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Bernoulli distribution $\mathrm{Ber}(x, y, p)$](../../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/bernoulli-and-two-point-distributions/bernoulli-measure.md)
- [Independence of σ-fields, random variables and events](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)

## Proof depends on

- [Uniqueness of the proposed bit in a Ben-Or round](ben-or-proposal-uniqueness.md)
- [A Ben-Or decision locks the next round](ben-or-decision-lock.md)
- [Decisions in a locked Ben-Or round](ben-or-locked-decision.md)
- [Correct processes start every Ben-Or round](ben-or-progress.md)
- [Correct processes decide in a locked Ben-Or round](ben-or-correct-decisions.md)
- [Adoption from a proposal in a Ben-Or round](ben-or-adoption.md)
- [Lucky epochs in Ben-Or's protocol](ben-or-lucky-epoch.md)
- [A lucky Ben-Or epoch locks a round](ben-or-lucky-lock.md)
- [Fresh comparison bits for adaptively scheduled tosses](fresh-comparison-bits-for-adaptive-tosses.md)
- [Independent events sufficient for lucky Ben-Or epochs](independent-events-for-lucky-ben-or-epochs.md)

## Expansion

Check the information available to the strong adversary against the source. Apply the independent sufficient events to obtain a lucky epoch, then use the lock and progress results. For agreement compare decisions by round number even if their chronological order is reversed.

## Sources

- M. K. Aguilera and S. Toueg, [The correctness proof of Ben-Or’s randomized consensus algorithm](https://drive.google.com/file/d/1a8bmpcSlI8JqA0xb0_oPJBFh0JCA3Z0g/view), *Distributed Computing* 25 (2012) (published version, linked from the first author's homepage), §§2 to 4 (assumptions, consensus and protocol), §5.1, Corollaries 2 and 3 (safety, using Lemmas 1 to 3), §5.2, Lemma 4 and Corollary 4 (progress), Lemmas 5 and 6 and Figure 2 (two-round argument), Lemma 7 (probability step to expand), Lemma 8 (termination) and Theorem 1 (consensus).
