# Input-private evaluation of a keyed function

Let $F$ map each key $k \in K$ and input $x \in X$ to $F(k, x) \in Y$. A two-message protocol $P$ for these sets consists of a discrete probability distribution $\mu$ on a set $R$ of receiver coins, a set $M$ of receiver messages, a set $N$ of sender answers, and three maps

$$
\mathrm{request} \colon X \times R \to M, \qquad \mathrm{reply} \colon K \times M \to N, \qquad \mathrm{output} \colon X \times R \times N \to Y.
$$

The receiver, with input $x$, draws coins $r$ from $\mu$ and sends $\mathrm{request}(x, r)$. The sender, holding a key $k$, answers a message $m$ with $\mathrm{reply}(k, m)$, without randomness. On the answer $n$ the receiver outputs $\mathrm{output}(x, r, n)$.

The protocol $P$ is an *input-private evaluation* of $F$ if both of the following hold.

- *Correctness.* For every $x \in X$, every $k \in K$ and every $r$ in the support of $\mu$, the receiver's output $\mathrm{output}(x, r, \mathrm{reply}(k, \mathrm{request}(x, r)))$ is $F(k, x)$.
- *Input privacy.* For all $x, x' \in X$, the messages $\mathrm{request}(x, r)$ and $\mathrm{request}(x', r)$ have the same law when $r$ is drawn from $\mu$.

This is not the notion of an oblivious PRF: it asks nothing about what the receiver learns about $k$, and nothing of $F$.

## Sources

- A. Davidson, A. Faz-Hernandez, N. Sullivan and C. A. Wood, "Oblivious Pseudorandom Functions (OPRFs) Using Prime-Order Groups", RFC 9497, December 2023, <https://doi.org/10.17487/RFC9497>, Section 3 (the client obtains the PRF output and the server gains no information) and Section 7.1 (unconditional input secrecy).
