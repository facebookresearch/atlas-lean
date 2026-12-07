# Wrap case split for DReLU over an odd modulus

This page answers how the sign test $\mathrm{DReLU}$ of a value held in two additive shares over $\mathbb{Z}_n$, with $n$ odd, can be read off from integer comparisons on the sum of the lifts of the shares, so that secure comparisons can evaluate it.

Let $n$ be odd. The lift of an element of $\mathbb{Z}_n$ is its representative in $\{0,1,\dots,n-1\}$. Call $a\in\mathbb{Z}_n$ nonnegative when its lift is below $\lceil n/2\rceil$, and let $\mathrm{DReLU}(a)=1$ exactly when $a$ is nonnegative, and $\mathrm{DReLU}(a)=0$ otherwise. Let $a$ be additively shared, with shares whose lifts are $a_0,a_1\in[0,n)$ and $a_0+a_1\equiv a\pmod n$. Write $\mathbf 1\{P\}$ for the bit that is $1$ when $P$ holds and $0$ otherwise, and $\oplus$ for exclusive or of bits. Define the integer comparisons $\mathrm{wrap}=\mathbf 1\{a_0+a_1>n-1\}$, $\mathrm{lt}=\mathbf 1\{a_0+a_1>(n-1)/2\}$ and $\mathrm{rt}=\mathbf 1\{a_0+a_1>n+(n-1)/2\}$.

**Theorem.** $\mathrm{DReLU}(a)$ is $1\oplus\mathrm{lt}$ if $\mathrm{wrap}=0$ and $1\oplus\mathrm{rt}$ if $\mathrm{wrap}=1$.

## Depends on

None.

## Proof depends on

None.

## Expansion

If $a_0+a_1\le n-1$ then $a=a_0+a_1$ as integers and $a$ is nonnegative iff $a_0+a_1\le(n-1)/2$; otherwise $a=a_0+a_1-n$ and the threshold shifts by $n$.

## Sources

- Deevashwer Rathee, Mayank Rathee, Nishant Kumar, Nishanth Chandran, Divya Gupta, Aseem Rastogi, Rahul Sharma, "CrypTFlow2: Practical 2-Party Secure Inference", ACM CCS 2020, DOI 10.1145/3372297.3417274; numbers and equations from the author-deposited arXiv:2010.06457v1: §3.3 (Protocol for DReLU for general $\mathbb{Z}_n$), protocol logic of Algorithm 3.
