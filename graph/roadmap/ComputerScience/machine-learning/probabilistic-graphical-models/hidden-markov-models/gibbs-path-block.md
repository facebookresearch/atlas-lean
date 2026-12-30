# A Gibbs update of a path block preserves the target

Let $\Pi$ be a probability mass function on a product of finite sets $\mathcal Z\times\mathcal Y$.
Write $p_Y(y)=\sum_z\Pi(z,y)$. A block update keeps $y$ and draws a fresh $z'$ from a law $F_y$
on $\mathcal Z$. For $p_Y(y)>0$ require $F_y(z')=\Pi(z',y)/p_Y(y)$ for all $z'$. For
$p_Y(y)=0$ choose any probability law $F_y$. In a path update $\mathcal Z$ is the space of whole
paths, not the state set at one time.

The kernel $Q((z,y),(z',y'))=\mathbf 1_{y=y'}F_y(z')$ satisfies detailed balance and preserves
$\Pi$. More explicitly, for each fixed $y$ the flow between two states in its fiber is symmetric:

$$
\Pi(z,y)F_y(z')=\Pi(z',y)F_y(z).
$$

The incoming mass at $(z',y)$ is $\sum_z\Pi(z,y)F_y(z')=p_Y(y)F_y(z')=\Pi(z',y)$.
Neither identity assumes full support. There is no convergence assertion.

## Depends on

None.

## Proof depends on

- [Detailed balance gives a stationary distribution](../../bayesian-inference-and-sampling/markov-chain-monte-carlo/bind-eq-of-detailed-balance.md):
  between distinct fibers both flows vanish. Within a positive fiber the common flow is
  $\Pi(z,y)\Pi(z',y)/p_Y(y)$. On a null fiber all target masses are zero, so both flows vanish
  without evaluating a quotient.

## Related topics

- [Exact posterior path sampling](ffbs-posterior-path-law.md) supplies $F_y$ when the conditional
  on each positive fiber is a positive-likelihood hidden Markov posterior.
- [Single-coordinate Gibbs sampling](../../bayesian-inference-and-sampling/markov-chain-monte-carlo/invariant-gibbs-kernel.md)
  assumes every configuration has positive mass.

## Sources

- D. A. Levin and Y. Peres, with contributions by E. L. Wilmer,
  [*Markov Chains and Mixing Times*](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf),
  2nd ed., AMS (2017), §3.3.2, pp. 42–43, equations (3.6)–(3.7) for conditional resampling on
  the support, and §15.5, p. 223 for the fixed-block kernel in the Ising setting. For a fixed
  retained variable, the incoming-mass identity is §A.2.2, equation (A.9), p. 370, with the
  indicator of $z'$ and the event $Y=y$. Detailed balance is the symmetry of the conditional
  expectation projection in Lemma A.13 on two singleton indicators. Both identities concern
  only the values of the conditional law almost surely.
- M. D. Rasmussen, M. J. Hubisz, I. Gronau and A. Siepel,
  [*Genome-wide inference of ancestral recombination graphs*](https://journals.plos.org/plosgenetics/article?id=10.1371/journal.pgen.1004342),
  PLOS Genetics 10(5) (2014), e1004342, p. 6, for single-sequence threading as a conditional
  block update.
