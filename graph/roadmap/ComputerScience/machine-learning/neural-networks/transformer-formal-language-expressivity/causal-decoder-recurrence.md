# One step of a causal decoder from its component maps

Fix a nonempty finite token alphabet $\Sigma$, positive integers $d,h,m$
with $h\mid m$, and a positive even bit width $p$. Write $D_p$ for the
floats with a signed mantissa $a$ and a signed exponent $z$, each of
$p/2$ bits, representing $a2^z$. Take the arithmetic operations at that
precision and the following decoder components as given:

- an embedding $e:\Sigma\times\mathbb N\to D_p^m$;
- for each layer $1\le l\le d$ and head $1\le r\le h$, a similarity
  $s_{lr}:D_p^m\times D_p^m\to D_p$ and a value map
  $v_{lr}:D_p^m\to D_p^{m/h}$;
- a block $F_l:(D_p^{m/h})^h\times D_p^m\to D_p^m$ per layer and a
  classifier $\gamma:D_p^m\to\Sigma$.

For a nonempty prefix $x_1\ldots x_b$, set $H_i^0=e(x_i,i)$. At layer
$l$, abbreviate $u_j=H_j^{l-1}$. The visible positions $J_i$ are
$1\le j\le i$ for the causal mask and $1\le j<i$ for the strict causal
mask. Use the decoder's $p$-precision sums, products and divisions:

$$
\begin{aligned}
Z_{ir}&=\sum_{j\in J_i}s_{lr}(u_i,u_j),\\
A_{ir}&=\sum_{j\in J_i}\frac{s_{lr}(u_i,u_j)}{Z_{ir}}\,v_{lr}(u_j),\\
H_i^l&=F_l((A_{ir})_{r=1}^h,u_i).
\end{aligned}
$$

This page uses the empty sum convention for the first strict row: the
result is zero and no quotient is evaluated. For a nonempty row the
divisions must be defined. The next token is $\gamma(H_b^d)$.
With a beginning marker the indices instead start at zero at that marker,
including in the embedding, and the classifier still reads the last position.

## Sources

- W. Merrill and A. Sabharwal, [*The Expressive Power of Transformers with Chain of Thought*](https://proceedings.iclr.cc/paper_files/paper/2024/file/1f59721c106ea80f613299039112f651-Paper-Conference.pdf), ICLR 2024, §2.1, Definitions 1 and 2 and indexing convention, p. 4.
- W. Merrill and A. Sabharwal, [*The Parallelism Tradeoff: Limitations of Log-Precision Transformers*](https://aclanthology.org/2023.tacl-1.31.pdf), TACL 11 (2023), Appendix A, Definitions 13 to 15, p. 544 (float representation and iterated sum).
