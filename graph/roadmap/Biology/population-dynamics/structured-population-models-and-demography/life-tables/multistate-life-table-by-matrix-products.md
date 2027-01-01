# State distribution in a discrete-time multistate life table

Let $S$ be a finite state set containing a nonempty set of absorbing death states ($P_x(d, d) = 1$ for every death state $d$ and age $x$), and let $P_0, P_1, \dots$ be row-stochastic matrices on $S$, one for each integer age interval $[x, x+1)$, so the chain may be time-inhomogeneous. For a Markov chain $(Z_x)$ with these transition matrices and initial law $\pi_0$ (a row vector), the law of $Z_x$ is $\pi_x = \pi_0P_0P_1\cdots P_{x-1}$, the product taken in age order; matrices for different ages need not commute. Mass in the death states never decreases. Migration in and out of the cohort, observation at non-integer ages and continuous-time transition intensities are outside this statement.

## Proof depends on

- [One-interval survivor balance in a multistate life table](markov-chain-life-cycle-models/one-interval-survivor-balance.md)

## Expansion

A sound expansion specifies the following prerequisites and links their statements.

- Law of a time-inhomogeneous finite Markov chain at time $x$ as the ordered product of its transition matrices.

Apply the one-interval survivor balance with radix $N=1$, interval length $n=1$, and $p_x(i,j)=P_x(i,j)$ for living states $i,j$. Absorption makes the contribution from death states zero, so for each living state $j$ the lemma gives $\pi_{x+1}(j)=\sum_{i\in L}\pi_x(i)P_x(i,j)=(\pi_xP_x)(j)$, where $L$ is the set of living states. The remaining steps are to establish the death-state coordinates of the one-step law, iterate the full law in age order, and show that total mass in the death states does not decrease.

## Sources

- J. Ledent, *An Improved Methodology for Constructing Increment-Decrement Life Tables from the Transition Perspective*, IIASA Working Paper WP-80-104, 1980, discussion of equation (4), <http://pure.iiasa.ac.at/id/eprint/1365/1/WP-80-104.pdf>. The source states a special case or part of the statement; the rest is derived on this page.
