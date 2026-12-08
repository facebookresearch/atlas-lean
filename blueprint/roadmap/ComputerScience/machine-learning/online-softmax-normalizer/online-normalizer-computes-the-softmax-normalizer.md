# The online normalizer computes the softmax normalizer

Let $V \ge 1$ and $x_1, \dots, x_V \in \mathbb{R}$. Define $m_1 = x_1$, $d_1 = 1$ and, for $2 \le j \le V$,

$$m_j = \max(m_{j-1}, x_j), \qquad d_j = d_{j-1}\, e^{m_{j-1} - m_j} + e^{x_j - m_j}.$$

Then $m_V = \max_k x_k$ and $d_V = \sum_{j=1}^V e^{x_j - m_V}$. Consequently $e^{x_i - m_V} / d_V = \operatorname{softmax}(x)_i$ for every $i$.

The statement is about exact real arithmetic; it says nothing about rounding.

## Expansion

Statement prerequisites:

- [Softmax](../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)

Proof prerequisites:

- [Softmax](../attention-and-low-rank-adaptation/softmax-attention-basics/softmax.md)

The recurrence is verified by induction on the input length, using the exponential addition law.

## Remarks

The source's claims beyond the statement above. Milakov and Gimelshein's Algorithm 3 initializes "$m_0 \gets -\infty$" and "$d_0 \gets 0$" before its loop (§3, Algorithm 3, lines 1–6), and they write: "The algorithm 3 calculates both the maximum value $m$ and the normalization term $d$ in a single pass over input vector with negligible additional cost of two operations per vector element." (§3).

## Sources

- M. Milakov and N. Gimelshein, "Online normalizer calculation for softmax", arXiv:1805.02867, 2018, §3, Algorithm 3 and the proof of Theorem 1.
- T. Dao et al., "FlashAttention: Fast and Memory-Efficient Exact Attention with IO-Awareness", arXiv:2205.14135, 2022, §3.1 and Appendix C, proof of Theorem 1: the prefix maximum and normalizer invariant. For a singleton block the local maximum is $x_j$ and the local normalizer is $1$, giving the recurrence above.
