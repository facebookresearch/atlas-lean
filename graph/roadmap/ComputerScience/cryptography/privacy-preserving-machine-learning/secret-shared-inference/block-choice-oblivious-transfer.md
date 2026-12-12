# One-out-of-$k$ oblivious transfer of strings

For positive integers $k$ and $t$, the sender supplies $k$ strings $s_0,\ldots,s_{k-1}$ of $t$ bits each, and the receiver supplies an index $i\in\{0,\ldots,k-1\}$. The ideal transfer gives $s_i$ to the receiver and gives no output to the sender.

A comparison leaf with a $w$-bit input uses this interface with $k=2^w$ and $t=1$: the receiver's block selects one bit from the sender's table. It is one choice among all $2^w$ entries, not $w$ independent choices between pairs.

## Related interfaces

The [one-out-of-two and one-out-of-four interfaces](../../signatures-and-protocols/secure-multiparty-computation/oblivious-transfer-protocols/oblivious-transfer-functionalities.md) are the fixed-arity cases $k=2$ and $k=4$, respectively. The definition above specifies the ideal input and output for arbitrary $k$; it does not construct the transfer from a smaller one.

## Depends on

- [Ideal oracle calls and their private replies](../../signatures-and-protocols/secure-multiparty-computation/semi-honest-mpc-foundations/oracle-aided-protocols-and-perfect-privacy.md)

## Proof depends on

None.

## Sources

- Deevashwer Rathee et al., [CrypTFlow2: Practical 2-Party Secure Inference](https://doi.org/10.1145/3372297.3417274), ACM CCS 2020. [Author's version, p. 4, §2.2.2](https://arxiv.org/pdf/2010.06457v1#page=4) defines the functionality; [p. 5, Algorithm 1, steps 9–10, and “General case”](https://arxiv.org/pdf/2010.06457v1#page=5) give its block-width specialization.
