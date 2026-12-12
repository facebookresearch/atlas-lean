# Public-key encryption with explicit coins

For arbitrary types of messages $M$, public keys $PK$, secret keys $SK$, ciphertexts $C$ and coins $R$, a **public-key encryption scheme with explicit coins** consists of

- a probability mass function $\operatorname{Gen}$ on $PK\times SK$;
- a deterministic encryption function $\operatorname{Enc}:PK\to M\to R\to C$;
- a deterministic decryption function $\operatorname{Dec}:SK\to C\to \operatorname{Option}(M)$, where `none` represents rejection.

Thus encryption is deterministic once the public key, message and coin are fixed. No finiteness or decidable-equality hypothesis on these types is part of the scheme data.

## Remarks

The source's claims beyond the statement above.

- “A public-key encryption scheme $\operatorname{PKE}=(\operatorname{Gen},\operatorname{Enc},\operatorname{Dec})$ consists of three algorithms and a finite message space $M$ (which we assume to be efficiently recognizable). The key generation algorithm $\operatorname{Gen}$ outputs a key pair $(pk,sk)$, where $pk$ also defines a randomness space $R=R(pk)$. … If necessary, we make the used randomness of encryption explicit by writing $c:=\operatorname{Enc}(pk,m;r)$, where $r\leftarrow R$ and $R$ is the randomness space.” (Section 2.1, “Syntax”.)
- “We call a public-key encryption scheme $\operatorname{PKE}$ $\delta$-correct if $\mathbb E[\max_{m\in M}\Pr[\operatorname{Dec}(sk,c)\ne m\mid c\leftarrow\operatorname{Enc}(pk,m)]]\le\delta$, where the expectation is taken over $(pk,sk)\leftarrow\operatorname{Gen}$.” (Section 2.1, “Correctness”.) See [Correctness by counting failing coins](../delta-correct-iff-coin-count.md).
- “For $(pk,sk)\leftarrow\operatorname{Gen}$ and $m\in M$, we define the min-entropy of $\operatorname{Enc}(pk,m)$ by $\gamma(pk,m):=-\log\max_{c\in C}\Pr_{r\leftarrow R}[c=\operatorname{Enc}(pk,m;r)]$. We say that $\operatorname{PKE}$ is $\gamma$-spread if, for every key pair $(pk,sk)\leftarrow\operatorname{Gen}$ and every message $m\in M$, $\gamma(pk,m)\ge\gamma$. In particular, this implies that for every possible ciphertext $c\in C$, $\Pr_{r\leftarrow R}[c=\operatorname{Enc}(pk,m;r)]\le2^{-\gamma}$.” (Section 2.1, “Min-Entropy”.) See [Spreadness by counting ciphertext fibers](../gamma-spread-iff-coin-count.md).

## Sources

- Dennis Hofheinz, Kathrin Hövelmanns and Eike Kiltz, *A Modular Analysis of the Fujisaki–Okamoto Transformation*, Theory of Cryptography (TCC 2017), Part I, LNCS 10677, pp. 341–371, Section 2.1, <https://doi.org/10.1007/978-3-319-70500-2_12>, [author copy](https://people.inf.ethz.ch/dhofheinz/pdf/conf/tcc/HofheinzHK17.pdf).
