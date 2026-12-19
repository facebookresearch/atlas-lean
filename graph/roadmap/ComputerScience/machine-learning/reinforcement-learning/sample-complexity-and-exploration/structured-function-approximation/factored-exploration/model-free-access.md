# Model-free access through function profiles

Let $\mathcal X$ be a context space, $\mathcal A$ a nonempty finite action set and $\mathcal G$ a finite set of real functions on $\mathcal X\times\mathcal A$. The profile of $x$ records the values of every function at every action:

$$
\Phi_{\mathcal G}(x)=(g(x,a))_{g\in\mathcal G,\,a\in\mathcal A}.
$$

A learning algorithm is *model-free using $\mathcal G$* if throughout its execution its only access to each context $x$ is through $\Phi_{\mathcal G}(x)$. The functions can be action values, policies evaluated as action probabilities, or both.

## Depends on

None.

## Proof depends on

None.

## Sources

- W. Sun, N. Jiang, A. Krishnamurthy, A. Agarwal and J. Langford, [*Model-based RL in Contextual Decision Processes: PAC bounds and Exponential Improvements over Model-free Approaches*](https://proceedings.mlr.press/v99/sun19a/sun19a.pdf), COLT 2019, PMLR 99:2898–2933, §§2.1 and 3, Definition 1 and the paragraph following it.
- Same authors and title, [arXiv:1811.08540v3](https://arxiv.org/pdf/1811.08540v3), §3, Definition 1.
