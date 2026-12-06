# Sharpness and limits of Kingman's waiting-time bound

With deterministic interarrival times $U=1$, fix a mean service time $0<\rho<1$ and a service variance $\sigma^2=\rho^2c_s^2>0$. Among i.i.d. service laws with these moments, the supremum of the stationary mean waiting time is $\sigma^2/(2(1-\rho))$: two-point laws approach [Kingman's upper bound](kingman-mean-waiting-time-bound.md) as their upper point tends to infinity. This is sharpness over service laws with fixed moments, not a claim of exactness for every family approaching heavy traffic.

## Proof

Write $d=1-\rho$. Choose $b>\rho$ so large that $a=\rho-\sigma^2/(b-\rho)\ge0$. Put mass $p=\sigma^2/(\sigma^2+(b-\rho)^2)$ at $b$, and $1-p$ at $a$. Since $p=(\rho-a)/(b-a)$, the mean is $\rho$ and the variance is $(\rho-a)(b-\rho)=\sigma^2$.

For the stationary wait $W$, the unused time $I=(1-W-V)^+$ lies between $0$ and $1-a$. Its mean is $d$, so $E[I^2]\le(1-a)d$ and $\operatorname{Var}(I)\le d(\rho-a)$. The idle-time identity in the proof of Kingman's bound now gives

$$
0\le \frac{\sigma^2}{2d}-E[W]
=\frac{\operatorname{Var}(I)}{2d}
\le \frac{\rho-a}{2}=\frac{\sigma^2}{2(b-\rho)}.
$$

Letting $b\to\infty$ proves sharpness. If $\sigma^2=0$, service is identically $\rho$: the stationary wait and the bound are both zero, with no second atom.

## Heavy traffic need not give equality

For each integer $n\ge2$, set $\rho=1-1/n$, take deterministic service $V=\rho$, and let each independent interarrival equal $1+n$ with probability $1/(n^2+1)$ and $\rho$ otherwise. The two arrival values differ by $(n^2+1)/n$, so the mean is $\rho+1/n=1$. Their variance is $(1-\rho)((1+n)-1)=1$. Every increment $V-U$ is nonpositive: started empty the queue stays empty, and its stationary random-walk supremum is zero. Thus $E[W]=0$ throughout this family, whereas Kingman's bound is $1/(2(1-\rho))=n/2$ even as $\rho\uparrow1$.

## Depends on

- [Kingman's mean waiting-time bound](kingman-mean-waiting-time-bound.md)

## Sources

- Y. Chen and W. Whitt, “Algorithms for the upper bound mean waiting time in the GI/GI/1 queue”, *Queueing Systems* (2020), [definition (2.10) and Corollary 5.2](https://doi.org/10.1007/s11134-020-09649-9) (the two-point service laws and deterministic-arrival sharpness).
- J. F. C. Kingman, “Some inequalities for the queue GI/G/1”, *Biometrika* **49** (1962), 315–324 (the upper bound used for comparison).
