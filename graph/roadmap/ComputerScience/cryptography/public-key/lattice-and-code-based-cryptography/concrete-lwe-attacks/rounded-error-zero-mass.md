# Zero mass of a rounded Gaussian modulo a prime

Let $q$ be an odd prime, let $\sigma=\alpha q\ge 1$, and let $\eta$ have the Arora–Ge error law $\Psi_\alpha$: take a centered real Gaussian of standard deviation $\sigma$, round to the nearest integer and reduce modulo $q$. There is an absolute constant $c>0$ such that

$$
\Pr[\eta=0]\ \ge\ \frac{c}{\sigma}.
$$

The event is equality to zero **modulo** $q$, not just equality to zero before reduction. This is a lower bound, not an assertion that zero has probability exactly $c/\sigma$.

## Depends on

- [The Arora–Ge rounded-error sample law](arora-ge-sample-law.md)

## Proof depends on

None.

## Sources

- S. Arora and R. Ge, “New Algorithms for Learning in Presence of Errors,” [*ICALP 2011*](https://doi.org/10.1007/978-3-642-22006-7_34); [author version](https://users.cs.duke.edu/~rongge/LPSN.pdf), §3, Lemma 3.2(2), p. 8. The lower bound is stated here in the range $\sigma\ge1$.
