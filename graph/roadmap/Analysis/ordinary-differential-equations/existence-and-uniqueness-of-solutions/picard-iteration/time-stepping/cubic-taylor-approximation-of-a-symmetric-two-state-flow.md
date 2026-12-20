# Cubic Taylor approximation of a symmetric two-state flow

For $z'=Az$, $A=\begin{pmatrix}1&2\\2&1\end{pmatrix}$, consider the approximation $P_3(t)=I+tA+t^2A^2/2+t^3A^3/6$ to the exact time-$t$ evolution matrix $E(t)=e^{tA}$. Its two diagonal entries agree, as do its two off-diagonal entries:

$$P_3(t)=\begin{pmatrix}d(t)&b(t)\\b(t)&d(t)\end{pmatrix},\qquad d(t)=1+t+\tfrac52t^2+\tfrac{13}{6}t^3,\quad b(t)=2t+2t^2+\tfrac73t^3.$$

The following entries compare one cubic approximation over time $t$ with the exact evolution over the same time, rounded to eight decimal places.

| $t$ | Diagonal of $P_3(t)$ | Diagonal of $E(t)$ | Off-diagonal of $P_3(t)$ | Off-diagonal of $E(t)$ |
|---|---:|---:|---:|---:|
| $0.1$ | $1.12716667$ | $1.12734811$ | $0.22233333$ | $0.22251069$ |
| $1$ | $6.66666667$ | $10.22670818$ | $6.33333333$ | $9.85882874$ |

## Depends on

- [Matrix Operator](../../../linear-systems-and-fundamental-matrices/matrix-operator.md)
- [Transition semigroup of a continuous-time Markov chain](../../../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md): the matrix exponential is defined there by its series for any real square matrix; $P_3$ keeps the terms of degrees zero through three.

## Proof depends on

- [Exact evolution matrix for the system $x'=x+2y$, $y'=2x+y$](exact-evolution-of-a-symmetric-two-state-system.md): its diagonal and off-diagonal entries give the exact comparison values before rounding.

## Sources

- Jiří Lebl, [*Notes on Diffy Qs: Differential Equations for Engineers*](https://www.jirka.org/diffyqs/diffyqs.pdf), ed. 6, version 6.11, §3.8.5, p. 174 (four-term Taylor polynomial and the comparisons at $t=0.1$ and $t=1$); §3.8.3, Example 3.8.1, pp. 172–173, for the exact evolution matrix.
