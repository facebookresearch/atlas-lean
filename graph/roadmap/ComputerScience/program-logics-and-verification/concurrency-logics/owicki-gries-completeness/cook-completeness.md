# Relative completeness in the sense of Cook

Fix a first-order assertion language $L$ and a class $\mathcal S$ of programs using its function and predicate symbols. An interpretation $I$ gives a nonempty domain and interprets those symbols by functions and relations of the indicated arities. States assign domain elements to variables. Write $\sigma\models_I P$ for satisfaction of an assertion $P$ at state $\sigma$; truth in $I$ means satisfaction at every state.

Let $M_I(S,\sigma)$ consist of the final states of all terminating runs of $S$ from $\sigma$ in $I$. The [Final-state strongest postcondition](../../hoare-style-program-logics-and-verification-conditions/hoare-logic-metatheory/forward-verification/final-image.md) is then

$$
\operatorname{sp}_I(P,S)=\{\tau\mid \exists\sigma,\ \sigma\models_I P\ \land\ \tau\in M_I(S,\sigma)\}.
$$

The language $L$ is *expressive for $\mathcal S$ in $I$* if for each $L$-assertion $P$ and each $S\in\mathcal S$ there is an $L$-formula whose satisfying states in $I$ are exactly $\operatorname{sp}_I(P,S)$.

A proof system for $\mathcal S$ is *complete in the sense of Cook* if the following holds for every such $I$ in which $L$ is expressive. For all $L$-assertions $P,Q$ and $S\in\mathcal S$, if every state in $\operatorname{sp}_I(P,S)$ satisfies $Q$, the system derives $\{P\}\,S\,\{Q\}$ with all $L$-formulas true in $I$ available as premises. An empty set of final states makes the validity condition vacuous.

## Depends on

- [Final-state strongest postcondition](../../hoare-style-program-logics-and-verification-conditions/hoare-logic-metatheory/forward-verification/final-image.md)

## Proof depends on

None.

## Sources

- K. R. Apt and E.-R. Olderog, [*Fifty years of Hoare's Logic*](https://arxiv.org/pdf/1904.03917v1), author version arXiv:1904.03917v1 (2019), §4.1, p. 13 (interpretations, truth and partial correctness), and §4.2, pp. 14–15 (strongest postconditions, expressiveness and Cook completeness).
