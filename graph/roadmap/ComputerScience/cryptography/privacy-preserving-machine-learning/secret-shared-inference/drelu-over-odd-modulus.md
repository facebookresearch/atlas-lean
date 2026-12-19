# Sign test for additive shares over an odd modulus

Over $\mathbb{Z}_n$ with $n$ odd, call $a$ nonnegative when its lift is below $\lceil n/2\rceil$, and $\mathrm{DReLU}(a)=1$ exactly when $a$ is nonnegative. For shares with lifts $a_0,a_1\in[0,n)$, $a_0+a_1\equiv a$, and $\mathrm{wrap}=\mathbf 1\{a_0+a_1>n-1\}$, $\mathrm{lt}=\mathbf 1\{a_0+a_1>(n-1)/2\}$, $\mathrm{rt}=\mathbf 1\{a_0+a_1>n+(n-1)/2\}$, $\mathrm{DReLU}(a)$ is $1\oplus\mathrm{lt}$ if $\mathrm{wrap}=0$ and $1\oplus\mathrm{rt}$ if $\mathrm{wrap}=1$.

If $a_0>(n-1)/2$ then $\mathrm{lt}=1$, and if $a_0\le(n-1)/2$ then $\mathrm{rt}=0$, so party 0 knows which of the two tests is constant. In two's complement at width $\ell\ge1$, $\mathrm{DReLU}$ is the complement of the top bit, bit $\ell-1$, of the representation.

## Remarks

CrypTFlow2 defines $\mathrm{DReLU}$ over $\mathbb{Z}_n$ by $\mathrm{DReLU}(a)=1$ if $a<\lceil n/2\rceil$, and gives the case split and the constant test, for rings with an odd number of elements (§3.3). Over $\mathbb{Z}_L$, $L=2^\ell$, where values are encoded in two's complement, it notes $\mathrm{DReLU}(a)=1\oplus\mathrm{MSB}(a)$, with $\mathrm{MSB}(a)$ the most significant bit of $a$ (§1 and §3.2). Its Algorithms 3 and 4 evaluate the tests by calling the [millionaires’ comparison functionality](millionaires-functionality.md).

## Depends on

- [Additive secret sharing](../../signatures-and-protocols/secure-multiparty-computation/secret-sharing-schemes/additive-secret-sharing.md)

## Proof depends on

None.

## Expansion

If $a_0+a_1\le n-1$ then $a=a_0+a_1$ as integers and $a$ is nonnegative iff $a_0+a_1\le(n-1)/2$; otherwise $a=a_0+a_1-n$ and the threshold shifts by $n$. The two algorithms are separate protocol pages.

## Sources

- Deevashwer Rathee, Mayank Rathee, Nishant Kumar, Nishanth Chandran, Divya Gupta, Aseem Rastogi, Rahul Sharma, "CrypTFlow2: Practical 2-Party Secure Inference", ACM CCS 2020, DOI 10.1145/3372297.3417274; numbers and equations from the author-deposited arXiv:2010.06457v1: §1 and §3.2, and rendered pp. 6–7, §3.3, Algorithms 3 and 4.
