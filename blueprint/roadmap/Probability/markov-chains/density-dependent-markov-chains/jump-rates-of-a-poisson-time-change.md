# Jump rates of a Poisson time change

Let $X^N$ be the path constructed from independent unit-rate Poisson clocks in [the bounded lattice time-change equation](poisson-clock-construction-on-the-lattice.md), with the same $d,N,\Lambda$, rate functions $\beta_l$, and independent starting point $X^N_0$. Then $X^N$ is a continuous-time Markov chain on $N^{-1}\mathbb Z^d$ with the law of $X^N_0$ as its initial law. For $x\ne y$ its rate matrix is

$$q(x,y)=\begin{cases}N\beta_l(x)&\text{if }y=x+l/N\text{ for }l\in\Lambda,\\ 0&\text{otherwise},\end{cases}\qquad q(x,x)=-N\sum_{l\in\Lambda}\beta_l(x).$$

In particular a state $x$ with $\lambda(x)=N\sum_l\beta_l(x)=0$ is absorbing. At a state with $\lambda(x)>0$, the holding time has exponential law of rate $\lambda(x)$, and independently the next jump is $l/N$ with probability $N\beta_l(x)/\lambda(x)$.

## Depends on

- [Poisson clock construction of bounded lattice jump paths](poisson-clock-construction-on-the-lattice.md)

## Proof depends on

- [Path of a continuous-time Markov chain](../finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)

## Expansion

Given the observed jump history ending at $x$, use the conditional residual-gap law in the construction. For each $l$ with $N\beta_l(x)>0$, division by that speed gives an independent exponential candidate of rate $N\beta_l(x)$. For $s\ge 0$, multiplying the survival probabilities gives $e^{-s\lambda(x)}$ for the minimum. For an active channel $l$, the joint density for the holding time $s$ and winner $l$ is $N\beta_l(x)e^{-s\lambda(x)}$ on $s>0$, which factors into the holding-time density and the stated channel probability.

The conditional law of the next holding time and jump thus depends only on $x$. At times between jumps, exponential memorylessness gives the same conditional law after the elapsed holding time; at absorbing states there is no next jump. Use the non-explosion of the constructed paths to identify the Markov law and its rate matrix on the entire time axis.

## Sources

- S. N. Ethier and T. G. Kurtz, [*Markov Processes: Characterization and Convergence*](https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658), Wiley (1986), Chapter 6, §4, the lattice generator (4.1), the time-change equation (4.2), and Theorem 4.1(b)–(c), pp. 326–328. The rates here are the bounded finite-direction case on the rescaled lattice. Chapter 4, §2, equations (2.1)–(2.3), pp. 162–163, give the bounded-rate construction with exponential holding times and the absorbing case.
