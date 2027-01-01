# Sign test for additive shares over an odd modulus

Let $n$ be an odd natural number ($n=1$ is allowed). Call $a\in\mathbb{Z}_n$ nonnegative when its
lift in $\{0,\ldots,n-1\}$ is below $\lceil n/2\rceil$. The bit $\mathrm{DReLU}(a)$ is $1$
exactly when $a$ is nonnegative.

Let $a_0,a_1\in\{0,\ldots,n-1\}$ be share lifts with $a_0+a_1\equiv a\pmod n$. For the
integer sum $s=a_0+a_1$, define three bits:

$$
\mathrm{wrap}=\mathbf 1\{s>n-1\},\qquad
\mathrm{lt}=\mathbf 1\{s>(n-1)/2\},\qquad
\mathrm{rt}=\mathbf 1\{s>n+(n-1)/2\}.
$$

Then $\mathrm{DReLU}(a)$ is $1\oplus\mathrm{lt}$ if $\mathrm{wrap}=0$ and
$1\oplus\mathrm{rt}$ if $\mathrm{wrap}=1$, where $\oplus$ denotes XOR.
From $a_0$ alone, party 0 can identify a test whose value is independent of $a_1$:
if $a_0>(n-1)/2$ then $\mathrm{lt}=1$, and if $a_0\le(n-1)/2$ then $\mathrm{rt}=0$.

Number bits from zero at the least significant end, padding natural numbers with leading zeros.
For every integer width $\ell\ge1$ and natural number $x$, interpret $x\bmod 2^\ell$ in two's
complement. Its $\mathrm{DReLU}$ bit, equal to $1$ exactly when the signed value is nonnegative,
is the complement of bit $\ell-1$ of that residue.

For odd $n$, the following are equivalent:

- There is a bit position $i\in\mathbb{N}$ such that for every $a\in\mathbb{Z}_n$,
  $\mathrm{DReLU}(a)$ is the complement of bit $i$ of its lift.
- $n+1=2^k$ for some $k\in\mathbb{N}$.

## Remarks

The source's claims beyond the statement above. CrypTFlow2's Algorithms 3 and 4 evaluate these
tests with [millionaires' comparisons](block-recursive-millionaires-protocol.md) (not read; unverified).

## Sources

- Sign convention, comparison tests and two's-complement formula: Deevashwer Rathee, Mayank Rathee, Nishant Kumar, Nishanth Chandran, Divya Gupta, Aseem Rastogi, Rahul Sharma, "CrypTFlow2: Practical 2-Party Secure Inference", ACM CCS 2020, DOI 10.1145/3372297.3417274; numbers and equations from the author-deposited arXiv:2010.06457v1: §1 and §3.2, and rendered pp. 6–7, §3.3, Algorithms 3 and 4 (not read; unverified).
