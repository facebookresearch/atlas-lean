# The free coefficient and the even tail

In the normalized Bessel companion of positive integer order $n$, $b_{2n}$ is free. Once it is fixed, the remaining even coefficients are

$$b_{2n+2j}=a_{2j}\left(b_{2n}-\frac c2\sum_{k=1}^j\frac{2k+n}{k(k+n)}\right),\qquad j\ge0,$$

where $a_{2j}=(-1)^j n!/[4^j j!(n+j)!]$ belongs to $u_1$. Changing $b_{2n}$ adds a constant multiple of $u_1$ to $u_2$, without changing its lower coefficients or its logarithmic multiplier.

## Depends on

- [Normalization of the logarithmic Bessel companion](normalization-of-the-logarithmic-bessel-companion.md)

## Proof depends on

- [Recurrence for the logarithmic companion](recurrence-for-the-logarithmic-companion.md)
- [Resonance determines the logarithm coefficient](resonance-determines-the-logarithm-coefficient.md)
- [First difference of the Bessel tail quotient](first-difference-of-the-bessel-tail-quotient.md)

## Expansion


Sum the first differences of the quotient $q_j=b_{2n+2j}/a_{2j}$ from $1$ to $j$. Since $q_0=b_{2n}$, multiplying by $a_{2j}$ gives (4.72), including $j=0$ by the empty sum. With the logarithmic multiplier fixed, a shift $\delta$ in $b_{2n}$ changes the coefficient at index $2n+2j$ by $\delta a_{2j}$; in the companion ansatz (4.67), these changes contribute exactly $\delta u_1$ and leave the lower coefficients unchanged. The remaining proof dependency is the coefficient comparison that gives the companion recurrence (4.68).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=135), AMS GSM 140, §4.2, pp. 123–124, (4.64)–(4.68) and (4.71)–(4.72): the particular tail and the freedom to add a multiple of the first solution are stated. The general variation-of-constants calculation for a first-order difference equation is posed as an exercise in Problem 4.9, pp. 126–127.
