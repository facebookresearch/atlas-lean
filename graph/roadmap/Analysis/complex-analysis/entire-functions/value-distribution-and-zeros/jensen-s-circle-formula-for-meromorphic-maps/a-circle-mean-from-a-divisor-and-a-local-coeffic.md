# A circle mean from a divisor and a local coefficient

Let $c\in\mathbb C$, $R\in\mathbb R\setminus\{0\}$, and let $f:\mathbb C\to\mathbb C$ be meromorphic on the closed disc of radius $|R|$ about $c$. Write $D$ for its divisor there and $b$ for its trailing coefficient at $c$. The mean of $\log|f|$ along $c+Re^{i\theta}$ equals $\sum_{u\ne c}D(u)\log(|R|/|c-u|)+D(c)\log|R|+\log|b|$. Only nonzero divisor terms enter the sum, and the total logarithm takes value zero at zero. Here $u$ ranges over the complex plane, $D(u)$ is the signed multiplicity (zero outside the disc), and $b$ is the coefficient of the first nonvanishing local power when the order is finite, or zero under the default convention. The angular mean is over one full turn.

Source: Mathlib, [`MeromorphicOn.circleAverage_log_norm`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Complex/JensenFormula.lean#L300 "MeromorphicOn.circleAverage_log_norm").
