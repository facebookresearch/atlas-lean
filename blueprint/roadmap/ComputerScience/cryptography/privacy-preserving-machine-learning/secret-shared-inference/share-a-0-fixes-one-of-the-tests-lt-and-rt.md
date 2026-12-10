# Share a_0 fixes one of the tests lt and rt

This page concerns the two threshold tests on the sum of two additive shares over $\mathbb{Z}_n$, with $n$ odd, that are used to evaluate the sign test $\mathrm{DReLU}$. It asks what party 0 can tell about these tests from its own share alone.

Let $n$ be odd. The lift of an element of $\mathbb{Z}_n$ is its representative in $\{0,1,\dots,n-1\}$. Let $a\in\mathbb{Z}_n$ be additively shared between party 0 and party 1, who hold shares whose lifts are $a_0,a_1\in[0,n)$ respectively, with $a_0+a_1\equiv a\pmod n$. Write $\mathbf 1\{P\}$ for the bit that is $1$ when $P$ holds and $0$ otherwise. The two tests are the integer comparisons $\mathrm{lt}=\mathbf 1\{a_0+a_1>(n-1)/2\}$ and $\mathrm{rt}=\mathbf 1\{a_0+a_1>n+(n-1)/2\}$.

**Lemma.** If $a_0>(n-1)/2$ then $\mathrm{lt}=1$, and if $a_0\le(n-1)/2$ then $\mathrm{rt}=0$, so party 0 knows which of the two tests is constant.

## Depends on

None.

## Proof depends on

None.

## Sources

- Deevashwer Rathee, Mayank Rathee, Nishant Kumar, Nishanth Chandran, Divya Gupta, Aseem Rastogi, Rahul Sharma, "CrypTFlow2: Practical 2-Party Secure Inference", ACM CCS 2020, DOI 10.1145/3372297.3417274; numbers and equations from the author-deposited arXiv:2010.06457v1: §3.3 (Protocol for DReLU for general $\mathbb{Z}_n$), Optimizations paragraph, Algorithm 4.
