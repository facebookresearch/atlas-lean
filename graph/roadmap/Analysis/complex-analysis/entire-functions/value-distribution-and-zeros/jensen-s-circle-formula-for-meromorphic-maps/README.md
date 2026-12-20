# Jensen’s circle formula for meromorphic maps

Let $c\in\mathbb C$, $R\in\mathbb R\setminus\{0\}$, and let $f:\mathbb C\to\mathbb C$ be meromorphic on the closed disc of radius $|R|$ about $c$. Write $D$ for its divisor there and $b$ for its trailing coefficient at $c$. The mean of $\log|f|$ along $c+Re^{i\theta}$ equals $\sum_{u\ne c}D(u)\log(|R|/|c-u|)+D(c)\log|R|+\log|b|$. Only nonzero divisor terms enter the sum, and the total logarithm takes value zero at zero. Here $u$ ranges over the complex plane, $D(u)$ is the signed multiplicity (zero outside the disc), and $b$ is the coefficient of the first nonvanishing local power when the order is finite, or zero under the default convention. The angular mean is over one full turn.

## Idea

A zero on the boundary has weight $\log 1=0$. Moving a zero closer to the centre increases its weight; the separate centre term avoids a division by zero.

## Statements

- [A circle mean from a divisor and a local coefficient](a-circle-mean-from-a-divisor-and-a-local-coeffic.md) (`MeromorphicOn.circleAverage_log_norm`)
