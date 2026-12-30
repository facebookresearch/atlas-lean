# Mean coalition score in one marked column

Let $1 \le s \le c$ be integers. In one column of [Tardos's fingerprint code](tardos-s-fingerprint-code.md), put $t=1/(300c)$ and $a=\arcsin\sqrt t$. Draw $r$ uniformly on $[a,\pi/2-a]$, put $p=\sin^2 r$, and given $p$ draw $s$ independent bits $B_j$ of bias $p$.

Let $Y$ be a bit chosen from the vector $B$ and independent random coins, without seeing $p$. Impose the [marking condition](../differential-privacy/marking-feasible.md): on either constant vector the output is its common bit. With $U(p,b)$ the [Tardos weight](../differential-privacy/tardos-weight.md),

$$
\mathbb E\!\left[Y\sum_{j=1}^s U(p,B_j)\right]
\ge \frac{2(1-t)^s-1}{\pi-4a} > \frac{31}{100}.
$$

## Expansion

Separate the two constant bit vectors from the mixed vectors in the bias integral. Check the endpoint estimate also for $s=1$, when the mixed sum is empty. Check the source for the code and marking conventions before formalization.

## Depends on

- [Tardos's fingerprint code](tardos-s-fingerprint-code.md)
- [Marking condition](../differential-privacy/marking-feasible.md)
- [Tardos weight](../differential-privacy/tardos-weight.md)

## Sources

- G. Tardos, "Optimal probabilistic fingerprint codes", *Journal of the ACM* 55(2), Article 10, 2008, DOI 10.1145/1346330.1346335. The bound here is derived from the definitions on the linked pages.
