# Discounted path loss with a constant discount factor

Use the payments and the loss $L_\tau(x)$ of a path $x=(x_\tau,\dots,x_n)$ from the [first-step split of discounted path payments](first-step-split-of-discounted-path-payments.md). Suppose that all discount factors are equal: $v_j(k)=v>0$ for all $j\in S$ and $0\le k<n$. Then

$$
L_\tau(x)=\sum_{k=\tau}^{n-1}v^{k-\tau}\bigl(a_{x_k}(k)+v\,a_{x_kx_{k+1}}(k+1)\bigr)+v^{n-\tau}a_{x_n}(n).
$$

For $v=1/(1+i)$ with $i>-1$ the right side is the prospective loss on the path $x$ in the [model with a flat interest rate](state-wise-reserve-in-a-markov-chain-model.md). So with the same path weights the two models give the same state-wise reserves at every date and in every state.

## Depends on

- [First-step split of discounted path payments](first-step-split-of-discounted-path-payments.md), for $L_\tau(x)$
- [State-wise actuarial reserve in a discrete-time Markov chain model](state-wise-reserve-in-a-markov-chain-model.md)

## Proof depends on

- [Sum over a finite set](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md), for the shift of the index in the transition payments

## Expansion

Compare the formula with the prospective loss in the article cited below.

## Sources

- W. Hürlimann, *Biometric Solvency Risk for Portfolios of General Life Contracts (II) The Markov Chain Approach*, in N. Banaitiene (ed.), *Risk Management: Current Issues and Challenges*, IntechOpen, 2012, Chapter 1, pp. 3–30, <https://doi.org/10.5772/48374>, Section 3, equations (12) and (14), p. 7: background, for the cash flow and the prospective loss with a flat interest rate.
- The comparison and its proof are derived here.
