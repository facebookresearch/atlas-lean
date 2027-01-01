# Hattendorff theorem on yearly losses

For a life insurance contract with prospective reserves, the insurer's yearly losses have mean zero and are uncorrelated, so the variance of the total loss is the discounted sum of the yearly loss variances.

**Setting.** A contract on a life aged $x$ runs for integer years $k=0,\dots,n-1$, with curtate future lifetime $K$, one-year discount factor $v\in(0,1]$, premium $\pi_k$ paid at the start of year $k+1$ if alive, and death benefit $c_{k+1}$ paid at the end of year $k+1$ on death in that year. Survival probabilities are $_{k}p_x$, with $q_{x+k}=1-p_{x+k}$. Reserves are defined prospectively and satisfy $V_n=0$ and

$$
V_k+\pi_k=v\big(q_{x+k}\,c_{k+1}+p_{x+k}\,V_{k+1}\big),\qquad k=0,\dots,n-1.
$$

The loss in year $k+1$ is $\Lambda_k=0$ if $K<k$, $\Lambda_k=vc_{k+1}-(V_k+\pi_k)$ if $K=k$, and $\Lambda_k=vV_{k+1}-(V_k+\pi_k)$ if $K\ge k+1$. Let $L$ be the present value of benefits minus premiums.

**Theorem (Hattendorff).** $L-V_0=\sum_{k=0}^{n-1}v^k\Lambda_k$; each $\Lambda_k$ has mean zero; $\operatorname{Cov}(\Lambda_j,\Lambda_k)=0$ for $j\ne k$; and

$$
\operatorname{Var}(L)=\sum_{k=0}^{n-1}v^{2k}\operatorname{Var}(\Lambda_k),\qquad \operatorname{Var}(\Lambda_k)={}_{k}p_x\,p_{x+k}\,q_{x+k}\,v^2\big(c_{k+1}-V_{k+1}\big)^2.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- H. U. Gerber, Life Insurance Mathematics, 3rd ed., Springer (1997); [Springer chapter record from the book](https://doi.org/10.1007/978-3-662-03460-6_3)
