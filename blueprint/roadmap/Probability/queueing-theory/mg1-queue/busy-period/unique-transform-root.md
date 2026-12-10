# Uniqueness of the real transform root

Let $B\ge 0$ have finite positive mean $m$, and let $\widetilde B(u)=E[e^{-uB}]$ for $u\ge 0$. Suppose $\lambda>0$ and $\rho=\lambda m<1$. For each real $s>0$, there is exactly one $x\in[0,1]$ satisfying

$$
x=\widetilde B(s+\lambda-\lambda x).
$$

## Proof idea

Write $T_s(x)=E[e^{-(s+\lambda-\lambda x)B}]$. It maps $[0,1]$ into itself. For fixed $b\ge 0$, the derivative in $x$ of $e^{-(s+\lambda-\lambda x)b}$ lies between $0$ and $\lambda b$ throughout this interval. Applying the mean value theorem before taking expectations gives $|T_s(x)-T_s(y)|\le\lambda E[B]|x-y|=\rho|x-y|$. Thus $T_s$ is a contraction on the complete interval $[0,1]$.

## Depends on

- [Moments from generating functions and Laplace–Stieltjes transforms](../moments-from-generating-functions-and-laplace-stieltjes-transforms.md)

## Proof depends on

- [Mean value theorem for real functions](../../../../Analysis/real-functions/differential-calculus/mean-value-theorem.md)
- [Fixed points on a complete invariant set](../../../../Analysis/fixed-point-theory/banach-contraction-principle/exists-fixed-point-in-complete-invariant-set.md)
- [Banach's fixed-point theorem: uniqueness](../../../../Analysis/fixed-point-theory/banach-contraction-principle/fixed-point-unique.md)

## Sources

- J. Abate and W. Whitt, [“Solving probability transform functional equations for numerical inversion”](https://www.columbia.edu/~ww2040/solve.pdf), *Operations Research Letters* (1992), §1, equations (1.3)–(1.6) and the uniqueness statement following (1.6). They use one mean service time as the time unit: their service time is $B/m$, arrival rate is $\rho=\lambda m$, and transform argument is $ms$.
