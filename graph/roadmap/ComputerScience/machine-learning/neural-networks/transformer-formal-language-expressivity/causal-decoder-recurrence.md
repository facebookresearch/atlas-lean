# One step of a causal decoder from its component maps

Fix a nonempty finite token alphabet $\Sigma$, positive integers $d,h,m$
with $h\mid m$, and a positive even bit width $p$. Write $D_p$ for the
floats with a signed mantissa $a$ and a signed exponent $z$, each of
$p/2$ bits, representing $a2^z$. Take the following components as given:

- an embedding $e:\Sigma\times\mathbb N\to D_p^m$;
- for each layer $1\le l\le d$ and head $1\le r\le h$, a score map
  $s_{lr}:D_p^m\times D_p^m\to D_p$ and a value map
  $v_{lr}:D_p^m\to D_p^{m/h}$;
- a block $F_l:(D_p^{m/h})^h\times D_p^m\to D_p^m$ per layer and a
  classifier $\gamma:D_p^m\to\Sigma$.

For a nonempty prefix $x_1\ldots x_b$, set $H_i^0=e(x_i,i)$. At layer
$l$, abbreviate $u_j=H_j^{l-1}$. The visible positions $J_i$ are
$1\le j\le i$ for the causal mask and $1\le j<i$ for the strict causal
mask. Write $a_j=s_{lr}(u_i,u_j)$ for a fixed row $i$ and head $r$.

Write $\otimes_p$ and $\div_p$ for the decoder's given deterministic
$p$-precision product and quotient. A sum $\bigoplus_p$ aligns all terms
at the minimum representable exponent, adds their integer coefficients
exactly and applies the truncated float conversion once to the total
(TACL 2023, Definitions 13 to 15). Vector operations act coordinatewise.
For $J_i\ne\varnothing$ distinguish two rules. In the second rule this
page uses the indicated precision convention for the ideal weights:

- **Normalized similarities** (ICLR 2024, Definition 2): $a_j$ is the
  nonnegative similarity, already exponentiated for softmax. With
  $Z=\bigoplus_{p,j\in J_i}a_j$, use weights $w_j=a_j\div_p Z$.
- **Saturated attention** (ICLR 2024, §2.1; TACL 2022, Definition 3):
  form $S=\{j\in J_i:a_j=\max_{k\in J_i}a_k\}$ from the entire visible
  row. The ideal weights average all values in $S$ equally. Here the
  finite-precision weights are $w_j=1\div_p |S|$ on $S$ and zero
  elsewhere, with the count represented exactly.

For either rule require the indicated quotients to be defined and set

$$
A_{ir}=\bigoplus_{p,j\in J_i}\bigl(w_j\otimes_p v_{lr}(u_j)\bigr).
$$

This page takes $A_{ir}=0$ for an empty row without taking a maximum or
forming a quotient. Set $H_i^l=F_l((A_{ir})_{r=1}^h,u_i)$.
The next token is $\gamma(H_b^d)$. With a beginning marker the indices
instead start at zero at that marker, including in the embedding, and the
classifier still reads the last position.

## Depends on

- [Softmax](../../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)

## Sources

- W. Merrill and A. Sabharwal, [*The Expressive Power of Transformers with Chain of Thought*](https://proceedings.iclr.cc/paper_files/paper/2024/file/1f59721c106ea80f613299039112f651-Paper-Conference.pdf), ICLR 2024, §2.1, Definitions 1 and 2, indexing and saturated attention, pp. 4 and 5; Appendix A.3, p. 12 (exponential similarity).
- W. Merrill, A. Sabharwal and N. A. Smith, [*Saturated Transformers are Constant-Depth Threshold Circuits*](https://aclanthology.org/2022.tacl-1.49.pdf), TACL 10 (2022), §§3.2 and 3.3, pp. 845 and 846, Definitions 1 and 3 (row weights and ties).
- W. Merrill and A. Sabharwal, [*The Parallelism Tradeoff: Limitations of Log-Precision Transformers*](https://aclanthology.org/2023.tacl-1.31.pdf), TACL 11 (2023), Appendix A, Definitions 13 to 15, p. 544 (float representation and iterated sum).
