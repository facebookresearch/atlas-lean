# Autoregressive decoding by a rational transformer

Fix a rational transformer encoder and decoder of width $d\ge 1$, a seed $y_0=s\in\mathbb Q^d$ and a requested output length $r\ge 0$. For a nonempty word $w=w_1\cdots w_n$ over a finite alphabet $\Sigma$, let $f:\Sigma\to\mathbb Q^d$ embed the letters. Without positional information, the encoder memory $E$ is computed from $f(w)=(f(w_1),\ldots,f(w_n))$. Reuse that memory at every step:

$$
y_{t+1}=\operatorname{Dec}(E,(y_0,\ldots,y_t))\qquad (0\le t<r).
$$

The output $\operatorname{Trans}(f(w),s,r)$ is $(y_1,\ldots,y_r)$, empty for $r=0$. The seed is not an output. The restriction to nonempty inputs keeps the encoder's attention rows nonempty.

With positional encoding $P:\mathbb N\to\mathbb Q^d$, the encoder instead receives $f(w_i)+P(i)$ at position $i$, starting at $1$. At step $t$ the decoder receives $(y_j+P(j+1))_{j=0}^t$, including the shifted seed.

For recognition, fix a set $B\subseteq\mathbb Q^d$ of final vectors. A nonempty word is accepted if **some** positive output length $r$ gives $y_r\in B$; there is no fixed upper bound on $r$. The source writes $r\in\mathbb N$; the output for $r=0$ is empty and has no last vector, so only a positive $r$ can witness acceptance. The recognized language is the set of accepted nonempty words. The letter embedding must be computable by a Turing machine in time polynomial in $|\Sigma|$, the positional encoding in time polynomial in the bit length of its index, and membership in $B$ decidable in time polynomial in the bit length of the vector.

## Depends on

- [Rational transformer encoder and decoder layers](rational-transformer-layers.md)
- [Time-bounded multi-tape machine](../../../TheoryOfComputation/complexity-classes/time-and-space-classes-on-multi-tape-machines/time-bounded-by.md)

## Proof depends on

None.

## Sources

- J. Pérez, P. Barceló and J. Marinković, [*Attention is Turing Complete*](https://jmlr.csail.mit.edu/papers/volume22/20-302/20-302.pdf), JMLR 22 (2021), §2, Definition 1 and the restrictions following it, p. 4; §3, equation (11), p. 7; §3.2, p. 9.
