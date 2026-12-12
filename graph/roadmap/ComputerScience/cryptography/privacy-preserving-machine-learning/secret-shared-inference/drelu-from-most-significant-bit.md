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

- “Note that $\operatorname{DReLU}(a)=(1\oplus\operatorname{MSB}(a))$, where $\operatorname{MSB}(a)$ is the most significant bit of $a$.” (Section 3.2.)
- “$P_0$ & $P_1$ invoke an instance of $F_{\mathrm{MILL}}^{\ell-1}$, where $P_0$'s input is $2^{\ell-1}-1-x_0$ and $P_1$'s input is $x_1$. For $b\in\{0,1\}$, $P_b$ learns $\langle\operatorname{carry}\rangle_b^B$.” (Section 3.2, Algorithm 2, step 2.)
- “For $b\in\{0,1\}$, $P_b$ sets $\langle\operatorname{DReLU}\rangle_b^B=\operatorname{msb}_b\oplus\langle\operatorname{carry}\rangle_b^B\oplus b$.” (Section 3.2, Algorithm 2, step 3.)
- “By correctness of $F_{\mathrm{MILL}}^{\ell-1}$, $\operatorname{Reconst}_B(\langle\operatorname{carry}\rangle_0^B,\langle\operatorname{carry}\rangle_1^B)=\mathbf 1\{(2^{\ell-1}-1-x_0)<x_1\}=\mathbf 1\{(x_0+x_1)>2^{\ell-1}-1\}$.” (Section 3.2, “Correctness and security”.)

## Sources

- Deevashwer Rathee, Mayank Rathee, Nishant Kumar, Nishanth Chandran, Divya Gupta, Aseem Rastogi and Rahul Sharma, *CrypTFlow2: Practical 2-Party Secure Inference*, ACM CCS 2020, Section 3.2 and Algorithm 2, <https://doi.org/10.1145/3372297.3417274>; author-deposited version <https://arxiv.org/abs/2010.06457v1>.
