# Proportion invariance of transformer outputs without positional encodings

Fix a rational encoder and autoregressive decoder of width $d\ge 1$ **without positional encodings**. Every attention in the encoder and the decoder normalizes its scores either pointwise or by hard attention, in the sense of the rational attention of Pérez, Barceló and Marinković. Let $f:\Sigma\to\mathbb Q^d$ be any embedding of a finite alphabet, $s\in\mathbb Q^d$ any seed and $r\ge 0$ any integer.

For a nonempty word $w$, let $N_a(w)$ count its occurrences of the letter $a$ and let $|w|$ denote its length. For any two nonempty words $u,w$ over $\Sigma$,

$$
\left(\forall a\in\Sigma,\quad \frac{N_a(u)}{|u|}=\frac{N_a(w)}{|w|}\right)
\quad\Longrightarrow\quad
\operatorname{Trans}(f(u),s,r)=\operatorname{Trans}(f(w),s,r).
$$

The equality is of the entire output sequences, even when the input lengths differ. At $r=0$ both outputs are empty.

## Depends on

- [Rational attention and averaging over maxima](rational-attention.md)
- [Rational transformer encoder and decoder layers](rational-transformer-layers.md)
- [Autoregressive decoding by a rational transformer](rational-autoregressive-decoding.md)

## Proof depends on

None.

## Sources

- J. Pérez, P. Barceló and J. Marinković, [*Attention is Turing Complete*](https://jmlr.csail.mit.edu/papers/volume22/20-302/20-302.pdf), JMLR 22 (2021), §3.1, Proposition 3, p. 8, with §3, pp. 5–7, and Appendix A, equations (18)–(20) and the output induction, pp. 21–24.
