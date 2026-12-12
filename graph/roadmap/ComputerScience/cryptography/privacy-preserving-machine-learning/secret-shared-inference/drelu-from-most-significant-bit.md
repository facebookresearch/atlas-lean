# Sign bit of an additively shared ring element from a carry

Let $\ell\ge 2$ and let $a_0,a_1\in\mathbb N$ be representatives of two additive shares modulo $2^\ell$. Define

$$
\operatorname{msb}_\ell(a_b)
=
\text{the top bit of }a_b\bmod 2^\ell,
\qquad
x_b=a_b\bmod 2^{\ell-1},
$$

and let

$$
\operatorname{carry}_\ell(a_0,a_1)
=
\mathbf 1\!\left\{2^{\ell-1}-1<x_0+x_1\right\}.
$$

Then the top bit of the ring sum is

$$
\operatorname{msb}_\ell(a_0+a_1)
=
\operatorname{msb}_\ell(a_0)
\oplus
\operatorname{msb}_\ell(a_1)
\oplus
\operatorname{carry}_\ell(a_0,a_1).
$$

The representatives need not already lie in $[0,2^\ell)$: every displayed bit and low part is taken after reduction by the indicated power of two. The formula therefore includes sums that wrap modulo $2^\ell$.

## Remarks

The source's claims beyond the statement above.

For the separate protocol, see Rathee et al., Section 3.2, Algorithm 2.

## Sources

- Deevashwer Rathee, Mayank Rathee, Nishant Kumar, Nishanth Chandran, Divya Gupta, Aseem Rastogi and Rahul Sharma, *CrypTFlow2: Practical 2-Party Secure Inference*, ACM CCS 2020, Section 3.2 and Algorithm 2, <https://doi.org/10.1145/3372297.3417274>; author-deposited version <https://arxiv.org/abs/2010.06457v1>.
