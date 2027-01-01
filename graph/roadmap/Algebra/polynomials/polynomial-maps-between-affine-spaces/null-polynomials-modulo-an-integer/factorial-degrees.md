# The factorial degrees descend from the factorial threshold to the least prime divisor

Fix an integer $n\ge 2$ and let $p$ be its least prime divisor. For every positive integer $d$, let $s(d)=\min\{k\in\mathbb Z_{\ge 1}:d\mid k!\}$ be its factorial threshold. In particular, $s(1)=1$. For every positive integer $j$, write $D_n(j)=\gcd(n,j!)$.

The set of factorial degrees

$$B_n=\{s(D_n(j)):j\in\mathbb Z_{\ge 1},\ s(D_n(j))\ge p\}$$

is finite and nonempty. Let $t=|B_n|$ and list its elements in strictly decreasing order as $\beta_1,\ldots,\beta_t$. Then $\beta_1=s(n)$ and $\beta_t=p$. For every integer $i$ with $1\le i<t$,

$$\beta_{i+1}=s\bigl(\gcd(n,(\beta_i-1)!)\bigr).$$

If $t=1$, the two endpoints coincide and there is no recurrence step.

## Depends on

- [Least degree of a monic null polynomial](factorial-threshold.md)

## Proof depends on

- [Endpoints of the factorial gcd sequence](factorial-gcd-endpoints.md)
- [A factorial gcd first occurs at its own factorial threshold](factorial-gcd-first-occurrence.md)
- [A factorial gcd jumps exactly at a fixed point of the threshold map](factorial-gcd-jumps.md)

## Proof

Every $D_n(j)$ divides $n$, so it divides $s(n)!$ and has threshold at most $s(n)$. The gcd at $s(n)$ is $n$, so $s(n)$ occurs. The gcd at $p$ is greater than $1$, while all earlier gcds are $1$. Its first occurrence is therefore at $p$, so $s(D_n(p))=p$. Thus $B_n$ contains both endpoints and is contained in the finite interval between them.

If $b\in B_n$, choose a positive integer $j$ with $s(D_n(j))=b$. The first-occurrence identity gives $D_n(b)=D_n(j)$, so $s(D_n(b))=b$. Since $b\ge p\ge 2$, the gcd strictly increases at $b$ by the jump criterion.

Now fix $1\le i<t$ and put $r=\beta_i-1$. Then $r\ge p$, so $D_n(r)>1$. Its first occurrence $c=s(D_n(r))$ satisfies $p\le c\le r$, hence $c\in B_n$. The first-occurrence identity also shows that the gcd is constant at every index from $c$ through $r$. Thus none of the indices strictly between $c$ and $\beta_i$ is a factorial degree. Therefore $c=\beta_{i+1}$, as claimed.

## Sources

- E. Specker, N. Hungerbühler and M. Wasem, [*The ring of polyfunctions over ℤ/nℤ*](https://arxiv.org/pdf/2106.11788v2), Comm. Algebra 51 (2023), 116–134; arXiv:2106.11788v2, equation (2), p. 3, and §2.2, p. 7, equation (4) and the recurrence and proof immediately following it.
