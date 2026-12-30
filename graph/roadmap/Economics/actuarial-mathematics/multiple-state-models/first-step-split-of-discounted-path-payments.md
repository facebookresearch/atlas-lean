# First-step split of discounted path payments

Let $S$ be a finite nonempty state space and $n\ge 0$ an integer horizon. For $j,l\in S$, the real state payment at date $k$ is $a_j(k)=b_j(k)-\pi_j(k)$ for $0\le k\le n$, where $b_j(k)$ is the benefit and $\pi_j(k)\ge0$ is the premium. A transition from $j$ to $l$ ending at date $k$ pays $a_{jl}(k)\in\mathbb R$ at that date for $1\le k\le n$, with $a_{jj}(k)=0$. There are no later payments. For $0\le k<n$, the discount factor from $k+1$ back to $k$ is $v_j(k)>0$ when the state at $k$ is $j$.

For a path $x=(x_\tau,\ldots,x_n)$ in $S$ starting at an integer date $0\le\tau\le n$, put

$$
D_{\tau,m}(x)=\prod_{k=\tau}^{m-1}v_{x_k}(k)\quad(\tau\le m\le n).
$$

The loss valued at $\tau$ includes the state payment at $\tau$ but no payment for a transition into $x_\tau$ from an earlier date. It is

$$
L_\tau(x)=\sum_{m=\tau}^n D_{\tau,m}(x)a_{x_m}(m)
+\sum_{m=\tau+1}^n D_{\tau,m}(x)a_{x_{m-1}x_m}(m).
$$

Empty products are one and empty sums are zero. At the terminal date $L_n((s))=a_s(n)$. If $\tau<n$, write $s=x_\tau$, $j=x_{\tau+1}$ and $x'=(x_{\tau+1},\ldots,x_n)$. Then

$$
L_\tau(x)=a_s(\tau)+v_s(\tau)\bigl(a_{sj}(\tau+1)+L_{\tau+1}(x')\bigr).
$$

This identity applies to every path, regardless of its probability.

## Depends on

- [State-wise actuarial reserve in a discrete-time Markov chain model](state-wise-reserve-in-a-markov-chain-model.md), for the payment conventions only
- [Sum over a finite set](../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)
- `Finset.Ico` and `Finset.prod` for the discount product

## Proof depends on

- [Splitting a product at an interval endpoint](../../../Algebra/big-operators/splitting-a-product-at-an-interval-endpoint/statement.md)

## Expansion

Separate the definition of the discounted loss on a path from the terminal and one-step identities. The distinction between a payment for entering the next state and a payment for occupying it matters even on the last step.

## Sources

- The pathwise split with state- and date-dependent factors is derived here. The linked model supplies the payment dates and signs, not this variable-discount identity.
