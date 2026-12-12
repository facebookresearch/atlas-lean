# Millionaires’ comparison with Boolean-shared output

Party $P_0$ supplies an unsigned $\ell$-bit integer $x$ and $P_1$ supplies an unsigned $\ell$-bit integer $y$, where $\ell\ge 1$. The ideal millionaires’ functionality gives them a Boolean sharing of the strict comparison bit $b=\mathbf 1\{x<y\}$. It samples a uniform bit $r$, returns $r$ to $P_0$ and $r\oplus b$ to $P_1$. Thus each party gets one share, not the result of the comparison in the clear. Equal inputs give shares of zero.

## Depends on

- [Additive secret sharing, for two parties over the two-element field](../../signatures-and-protocols/secure-multiparty-computation/secret-sharing-schemes/additive-secret-sharing.md)

## Proof depends on

None.

## Sources

- Deevashwer Rathee et al., [CrypTFlow2: Practical 2-Party Secure Inference](https://doi.org/10.1145/3372297.3417274), ACM CCS 2020. [Author's version, p. 4, §2.2.1](https://arxiv.org/pdf/2010.06457v1#page=4) specifies Boolean sharing and reconstruction; [p. 5, §3.1, first paragraph](https://arxiv.org/pdf/2010.06457v1#page=5) specifies the inputs and shared output of the millionaires’ functionality.
