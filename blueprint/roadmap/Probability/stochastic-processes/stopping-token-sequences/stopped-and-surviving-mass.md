# Stopped and surviving mass at a token horizon

After $n$ predictions, the model has either emitted a stop or produced $n$ ordinary tokens. The weights of those two disjoint possibilities add to one, even if the model can run forever.

Let $V,q,r,p$ be as in [prefix and completed-string weights](prefix-and-completed-string-weights.md). For every integer $n\ge 0$, with $V^k$ the set of ordinary-token strings of length $k$,

$$
\sum_{k=0}^{n-1}\ \sum_{w\in V^k}p(w)+\sum_{u\in V^n}r(u)=1.
$$

At $n=0$ the first sum is empty, while $V^0=\{\varepsilon\}$. A string of length $n$ completing on the **next** prediction has not yet stopped at horizon $n$: its prefix belongs to the second sum.

## Proof idea

At each surviving prefix $u$, local normalization gives $r(u)=p(u)+\sum_{a\in V}r(ua)$. Sum over all length-$n$ prefixes. Each word of length $n+1$ has exactly one decomposition into a length-$n$ prefix and a last token, so replacing the surviving mass by its stop and continuation parts takes the horizon from $n$ to $n+1$. The argument starts at $r(\varepsilon)=1$ and makes no independence or almost-sure termination assumption.

## Depends on

- [Prefix and completed-string weights](prefix-and-completed-string-weights.md).

## Proof depends on

- [Prefix and completed-string weights](prefix-and-completed-string-weights.md).

## Sources

- L. Du et al., [*A Measure-Theoretic Characterization of Tight Language Models*, Definition 2.1 and Appendix D.2, equations (46a)–(48c)](https://aclanthology.org/2023.acl-long.543.pdf): first EOS at a specified position and no previous EOS as disjoint prefix events. The finite sum groups the first-EOS cases by their position and takes no limit.
