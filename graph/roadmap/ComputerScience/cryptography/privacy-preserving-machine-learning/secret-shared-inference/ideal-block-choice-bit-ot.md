# Ideal oblivious transfer with a block choice

For a positive integer $w$, put $I_w=\{0,\ldots,2^w-1\}$. The ideal one-out-of-$2^w$ bit oblivious transfer has a sender and a receiver. The sender supplies a bit vector $(b_k)_{k\in I_w}$, with $b_k\in\{0,1\}$ for each $k$. The receiver privately supplies a choice $c\in I_w$, interpreted as an unsigned $w$-bit block. The functionality returns exactly $b_c$ to the receiver and no output to the sender. This defines the ideal transfer, not a protocol implementing it.

## Remarks

For $w=1$ and $w=2$ this specializes to the bit-message instances of [ideal 1-out-of-2 and 1-out-of-4 oblivious transfer](../../signatures-and-protocols/secure-multiparty-computation/oblivious-transfer-protocols/oblivious-transfer-functionalities.md).

## Sources

- Deevashwer Rathee, Mayank Rathee, Nishant Kumar, Nishanth Chandran, Divya Gupta, Aseem Rastogi, and Rahul Sharma, “CrypTFlow2: Practical 2-Party Secure Inference,” ACM CCS, 2020. [Author-deposited version](https://arxiv.org/html/2010.06457v1), §2.2.2, definition of one-out-of-$k$ oblivious transfer, specialized to $k=2^w$ and one-bit messages; §3.1, Algorithm 1, lines 4 and 11–12.
